(define crg.decision
  Empty FuelPositive StepValid BranchFound EventMatches -> (if Empty terminal (if FuelPositive (if StepValid (if BranchFound (if EventMatches continue-step mismatch) mismatch) invalid-step) fuel)))
