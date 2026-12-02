#!/usr/bin/env python3
"""Additional laws testing the parallel runtime port against original Lean."""
import argparse
import json
from pathlib import Path
import sys


def main():
    p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    sys.path.insert(0,str(a.repo/'Shen/tests'))
    from test_kernel import atom, fixture, integer, remote, returned, var
    from test_runtime import bind, cons, nil, match
    cases=[]
    def tup(*xs):return {'kind':'tuple','elements':list(xs),'span':[]}
    def mp(*pairs):return {'kind':'map','entries':[{'key':k,'value':v,'span':[]} for k,v in pairs],'span':[]}
    def ls(*xs):
        result=nil()
        for x in reversed(xs):result=cons(x,result)
        return result
    def add(name,category,body,truth=True,arity=0,requires=None,proof='(normalize)',lean_proof=None):
        request=fixture(arity,body,requires);request['files'][-1]['contents'][0]['proof']['source']=proof
        def uses_maps(node):
            if isinstance(node,dict):return node.get('module')=='Erlang.maps' or any(uses_maps(x) for x in node.values())
            if isinstance(node,list):return any(uses_maps(x) for x in node)
            return False
        if uses_maps(body):request['files'][0]['imports'].append('Erlang.maps')
        cases.append({'id':name,'category':category,'expected_law_truth':truth,'expected_shen_accepts':truth,'shen_proof':proof,'lean_proof':lean_proof,'request':request})
    def equals(comp,expected):return bind(comp,'answer',remote('=:=',var('answer'),expected))
    def raised(klass,reason):return {'kind':'raise','class':klass,'reason':reason,'span':[]}
    def trying(comp,body,handler,token=True):
        # The reflexive comparison constrains the continuation binder to Term
        # even when the protected computation is a polymorphic literal raise.
        body=bind(remote('=:=',var('result'),var('result')),'typed_result',body)
        return {'kind':'try','computation':comp,'vars':[var('result')],'body':body,
                'exception_vars':[var('class'),var('reason')]+([var('exception')] if token else []),
                'handler':handler,'span':[]}
    def catches(comp,klass,reason):
        return trying(comp,returned(atom('false')),
                      remote('=:=',tup(var('class'),var('reason')),tup(atom(klass),reason)))

    for i,(x,y) in enumerate([(0,1),(1,1),(-7,3),(7,-3),(-7,-3),(2**200+123,2**99+7)]):
        for op,value in [('+',x+y),('-',x-y),('*',x*y),('div',(abs(x)//abs(y))*(-1 if (x<0)!=(y<0) else 1)),
                         ('rem',x-((abs(x)//abs(y))*(-1 if (x<0)!=(y<0) else 1))*y)]:
            add(f'numeric_{op}_{i}','integer arithmetic',equals(remote(op,integer(x),integer(y)),integer(value)))
        for op,value in [('<',x<y),('=<',x<=y),('>',x>y),('>=',x>=y)]:
            add(f'compare_{op}_{i}','integer comparison',equals(remote(op,integer(x),integer(y)),atom(str(value).lower())))
    for op in ['div','rem']:
        add(f'{op}_zero','arithmetic errors',catches(remote(op,integer(3),integer(0)),'error',atom('badarith')))
    for x in [-10,0,10,-(2**200+1)]:
        add(f'abs_{x}','integer unary',equals(remote('abs',integer(x)),integer(abs(x))))

    # Bitwise operations are exercised through the same bind-and-compare path
    # used by translated programs. Shift counts stay well below the checker's
    # deliberate work budget; huge signed *values* still test arbitrary
    # precision and two's-complement behavior.
    bit_values = [0, 1, -1, 0x55, -0x56, 2**200 + 123, -(2**200 + 123)]
    for i, value in enumerate(bit_values):
        add(f'bit_bnot_{i}', 'integer bitwise',
            equals(remote('bnot', integer(value)), integer(~value)))
    for i, (left, right) in enumerate([
        (0, 0), (0x55, 0x0f), (-1, 0x55), (-0x56, 0x0f),
        (2**200 + 123, 2**99 + 7), (-(2**200 + 123), 2**99 + 7),
    ]):
        for op, oracle in [('band', lambda: left & right),
                           ('bor', lambda: left | right),
                           ('bxor', lambda: left ^ right)]:
            add(f'bit_{op}_{i}', 'integer bitwise',
                equals(remote(op, integer(left), integer(right)), integer(oracle())))
    for i, (value, count) in enumerate([
        (1, 0), (1, 7), (-1, 7), (-0x56, 3),
        (2**200 + 123, 9), (-(2**200 + 123), 9),
        (5, -2), (-5, -2),
    ]):
        add(f'bit_bsl_{i}', 'integer bitwise',
            equals(remote('bsl', integer(value), integer(count)),
                   integer(value << count if count >= 0 else value >> -count)))
        add(f'bit_bsr_{i}', 'integer bitwise',
            equals(remote('bsr', integer(value), integer(count)),
                   integer(value >> count if count >= 0 else value << -count)))

    # Negative laws must fail at theorem checking, after their operations have
    # returned successfully. They guard the integrated result path against
    # accepting a plausible but incorrect signed result.
    for op, args, actual in [
        ('bnot', [7], ~7), ('band', [-1, 0x55], -1 & 0x55),
        ('bor', [0x55, 0x0f], 0x55 | 0x0f), ('bxor', [-1, 0x55], -1 ^ 0x55),
        ('bsl', [-3, 4], -3 << 4), ('bsr', [-3, 1], -3 >> 1),
    ]:
        wrong = actual + 1
        add(f'bit_{op}_false', 'integer bitwise false law',
            equals(remote(op, *(integer(arg) for arg in args)), integer(wrong)), False)

    vals=[integer(1),atom('true'),nil(),cons(integer(1),atom('tail')),tup(),mp()]
    predicates={'is_atom':lambda x:x['kind']=='atom','is_tuple':lambda x:x['kind']=='tuple',
                'is_map':lambda x:x['kind']=='map','is_list':lambda x:x['kind'] in ('nil','cons'),
                'is_number':lambda x:x['kind']=='integer','is_boolean':lambda x:x['kind']=='atom' and x['value'] in ('true','false')}
    for name,predicate in predicates.items():
        for i,value in enumerate(vals):
            add(f'{name}_{i}','type predicates',equals(remote(name,value),atom(str(predicate(value)).lower())))
        add(f'{name}_unknown_must_not_be_false','symbolic conservatism',equals(remote(name,var()),atom('false')),False,1,
            lean_proof=f'cases x0 <;> simp [«ensures/1», Erlang.erlang.«{name}/1», Erlang.erlang.«=:=/2»]')

    tuple12=tup(*[integer(i) for i in range(12)])
    add('tuple_size_12','tuples',equals(remote('tuple_size',tuple12),integer(12)))
    for index in [1,2,10,12]:
        add(f'element_{index}','tuples',equals(remote('element',integer(index),tuple12),integer(index-1)))
    for index in [-1,0,13,2**200]:
        add(f'element_invalid_{index}','tuple bounds',catches(remote('element',integer(index),tuple12),'error',atom('badarg')))
    add('setelement','tuples',equals(remote('setelement',integer(2),tup(atom('a'),atom('b')),atom('c')),tup(atom('a'),atom('c'))))
    add('tuple_pattern','tuple patterns',match(tup(integer(1),atom('b')),[(tup(var('a'),var('b')),remote('=:=',var('b'),atom('b')))]))
    add('list_hd','lists',equals(remote('hd',cons(integer(3),atom('tail'))),integer(3)))
    add('list_tl','lists',equals(remote('tl',cons(integer(3),atom('tail'))),atom('tail')))
    add('list_length','lists',equals(remote('length',ls(integer(1),integer(2))),integer(2)))
    add('list_improper_length','list errors',catches(remote('length',cons(integer(3),atom('tail'))),'error',atom('badarg')))
    add('append_improper_result','lists',equals(remote('++',ls(integer(1),integer(2)),atom('tail')),cons(integer(1),cons(integer(2),atom('tail')))))
    add('append_improper_left','list errors',catches(remote('++',cons(integer(1),atom('tail')),nil()),'error',atom('badarg')))

    def maps(name,*xs):return remote(name,*xs,module='Erlang.maps')
    m=mp((atom('a'),integer(1)),(atom('a'),integer(2)),(atom('b'),integer(3)))
    add('map_literal_last_binding','maps',equals(maps('get',atom('a'),m),integer(2)))
    add('map_find','maps',equals(maps('find',atom('a'),m),tup(atom('ok'),integer(2))))
    add('map_find_absent','maps',equals(maps('find',atom('missing'),m),atom('error')))
    add('map_get_absent','map errors',catches(maps('get',atom('missing'),m),'error',tup(atom('badkey'),atom('missing'))))
    add('map_badmap','map errors',catches(maps('get',atom('a'),integer(1)),'error',tup(atom('badmap'),integer(1))))
    add('map_is_key','maps',equals(maps('is_key',atom('a'),m),atom('true')))
    add('map_put','maps',bind(maps('put',atom('a'),integer(9),m),'m2',equals(maps('get',atom('a'),var('m2')),integer(9))))
    add('map_remove','maps',bind(maps('remove',atom('a'),m),'m2',equals(maps('is_key',atom('a'),var('m2')),atom('false'))))
    add('map_from_list','maps',bind(maps('from_list',ls(tup(atom('a'),integer(1)),tup(atom('a'),integer(2)))),'m2',equals(maps('get',atom('a'),var('m2')),integer(2))))
    add('map_exact_equality','map equality',remote('=:=',mp((atom('a'),integer(1)),(atom('b'),integer(2))),mp((atom('b'),integer(2)),(atom('a'),integer(1)))))
    add('map_shadow_equality','map equality',remote('=:=',m,mp((atom('a'),integer(2)),(atom('b'),integer(3)))))
    add('map_pattern','map patterns',match(m,[(mp((atom('a'),var('v'))),remote('=:=',var('v'),integer(2)))]))
    # If unknown keys were assumed distinct, this false universal law would pass.
    add('map_unknown_key_false_distinct','symbolic conservatism',
        bind(maps('put',var(),integer(9),mp((integer(1),integer(2)))),'m2',
             equals(maps('get',integer(1),var('m2')),integer(2))),False,1,
        lean_proof='simp [«ensures/1», Erlang.maps.«put/3», Erlang.maps.«get/2», Erlang.erlang.«=:=/2»]')

    for op in ['and','or']:
        for left in [False,True]:
            for right in [False,True]:
                value=(left and right) if op=='and' else (left or right)
                add(f'bool_{op}_{left}_{right}','boolean BIFs',equals(remote(op,atom(str(left).lower()),atom(str(right).lower())),atom(str(value).lower())))
    add('bool_not','boolean BIFs',equals(remote('not',atom('true')),atom('false')))
    add('bool_badarg','boolean errors',catches(remote('not',integer(0)),'error',atom('badarg')))
    add('bool_unknown_no_error','symbolic conservatism',trying(remote('not',var()),returned(atom('false')),returned(atom('true'))),False,1,
        lean_proof='cases x0 <;> simp [«ensures/1», Erlang.erlang.«not/1», Lynx.Except.tryWith]')

    for op,left,expected in [('andalso',False,False),('orelse',True,True)]:
        body={'kind':op,'left':returned(atom(str(left).lower())),'right':raised('throw',atom('never')),'span':[]}
        add(f'{op}_shortcircuit','short circuit',equals(body,atom(str(expected).lower())))
    for op,sourceop in [('andalso','and'),('orelse','or')]:
        for badbool in [False,True]:
            body={'kind':op,'left':returned(integer(1)),'right':returned(atom('true')),'badbool':badbool,'span':[]}
            reason=tup(atom('badbool'),atom(sourceop),integer(1)) if badbool else tup(atom('badarg'),integer(1))
            add(f'{op}_badbool_{badbool}','short circuit errors',catches(body,'error',reason))
    for klass in ['error','throw','exit']:
        add(f'try_{klass}','exception classes',catches(raised(klass,atom('original')),klass,atom('original')))
        rr={'kind':'reraise','exception':var('exception'),'reason':atom('new'),'span':[]}
        nested=trying(raised(klass,atom('original')),returned(atom('false')),rr)
        add(f'reraise_{klass}','exception reraising',catches(nested,klass,atom('new')))
    stack={'kind':'stacktrace','exception':var('exception'),'span':[]}
    add('stacktrace','exception stacktrace',trying(raised('throw',atom('x')),returned(atom('false')),equals(stack,nil())))
    add('try_success_body_escapes','exception scope',catches(trying(returned(atom('x')),raised('exit',atom('outer')),returned(atom('false'))),'exit',atom('outer')))
    add('try_handler_escapes','exception scope',catches(trying(raised('error',atom('x')),returned(atom('false')),raised('throw',atom('outer'))),'throw',atom('outer')))
    add('in_exact','membership',{'kind':'in','value':integer(2),'elements':[integer(1),integer(2)],'span':[]})
    # An arbitrary input is not evidence that an operation must raise.
    symbolic_operations=[('element_unknown_index',remote('element',var(),tup(integer(7)))),
                         ('element_unknown_tuple',remote('element',integer(1),var())),
                         ('maps_get_unknown_input',maps('get',atom('a'),var())),
                         ('maps_find_unknown_input',maps('find',atom('a'),var())),
                         ('maps_is_key_unknown_input',maps('is_key',atom('a'),var())),
                         ('maps_put_unknown_input',maps('put',atom('a'),integer(1),var())),
                         ('maps_remove_unknown_input',maps('remove',atom('a'),var())),
                         ('maps_size_unknown_input',remote('map_size',var())),
                         ('maps_from_list_unknown_pair',maps('from_list',cons(var(),nil())))]
    for name,comp in symbolic_operations:
        add(name,'symbolic error conservatism',trying(comp,returned(atom('false')),returned(atom('true'))),False,1,
            lean_proof='cases x0 <;> simp [«ensures/1», Lynx.Except.tryWith]')
    for op in ['andalso','orelse']:
        comp={'kind':op,'left':returned(var()),'right':returned(atom('true')),'span':[]}
        add(f'{op}_unknown_is_not_error','symbolic error conservatism',trying(comp,returned(atom('false')),returned(atom('true'))),False,1,
            lean_proof='cases x0 <;> simp [«ensures/1», Lynx.Except.tryWith]')
    a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps({'schema':1,'case_count':len(cases),'cases':cases},indent=2)+'\n')
    print(json.dumps({'cases':len(cases),'true':sum(c['expected_law_truth'] for c in cases)}))


if __name__=='__main__':main()
