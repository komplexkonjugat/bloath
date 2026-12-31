import OathKernel.PrivateLogSteps

namespace OathKernel

set_option maxRecDepth 8192

theorem privateSteps_all : privateSteps.foldlM (submit privateBase #[]) emptyBook = some privateSteps336End := by
  rw [privateSteps_eq]
  exact @joinLogs privateSteps0 (privateSteps24 ++ privateSteps48 ++ privateSteps72 ++ privateSteps96 ++ privateSteps120 ++ privateSteps144 ++ privateSteps168 ++ privateSteps192 ++ privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] emptyBook privateSteps0End privateSteps336End privateSteps0_ok
    (@joinLogs privateSteps24 (privateSteps48 ++ privateSteps72 ++ privateSteps96 ++ privateSteps120 ++ privateSteps144 ++ privateSteps168 ++ privateSteps192 ++ privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps0End privateSteps24End privateSteps336End privateSteps24_ok
    (@joinLogs privateSteps48 (privateSteps72 ++ privateSteps96 ++ privateSteps120 ++ privateSteps144 ++ privateSteps168 ++ privateSteps192 ++ privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps24End privateSteps48End privateSteps336End privateSteps48_ok
    (@joinLogs privateSteps72 (privateSteps96 ++ privateSteps120 ++ privateSteps144 ++ privateSteps168 ++ privateSteps192 ++ privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps48End privateSteps72End privateSteps336End privateSteps72_ok
    (@joinLogs privateSteps96 (privateSteps120 ++ privateSteps144 ++ privateSteps168 ++ privateSteps192 ++ privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps72End privateSteps96End privateSteps336End privateSteps96_ok
    (@joinLogs privateSteps120 (privateSteps144 ++ privateSteps168 ++ privateSteps192 ++ privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps96End privateSteps120End privateSteps336End privateSteps120_ok
    (@joinLogs privateSteps144 (privateSteps168 ++ privateSteps192 ++ privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps120End privateSteps144End privateSteps336End privateSteps144_ok
    (@joinLogs privateSteps168 (privateSteps192 ++ privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps144End privateSteps168End privateSteps336End privateSteps168_ok
    (@joinLogs privateSteps192 (privateSteps216 ++ privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps168End privateSteps192End privateSteps336End privateSteps192_ok
    (@joinLogs privateSteps216 (privateSteps240 ++ privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps192End privateSteps216End privateSteps336End privateSteps216_ok
    (@joinLogs privateSteps240 (privateSteps264 ++ privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps216End privateSteps240End privateSteps336End privateSteps240_ok
    (@joinLogs privateSteps264 (privateSteps288 ++ privateSteps312 ++ privateSteps336) privateBase #[] privateSteps240End privateSteps264End privateSteps336End privateSteps264_ok
    (@joinLogs privateSteps288 (privateSteps312 ++ privateSteps336) privateBase #[] privateSteps264End privateSteps288End privateSteps336End privateSteps288_ok
    (@joinLogs privateSteps312 (privateSteps336) privateBase #[] privateSteps288End privateSteps312End privateSteps336End privateSteps312_ok
    (privateSteps336_ok))))))))))))))

def privateStepsEnd := privateSteps336End

end OathKernel
