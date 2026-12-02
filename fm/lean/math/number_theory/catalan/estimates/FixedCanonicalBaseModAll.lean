import number_theory.catalan.determinants.FixedCanonicalBaseModRow0
import number_theory.catalan.determinants.FixedCanonicalBaseModRow1
import number_theory.catalan.determinants.FixedCanonicalBaseModRow10
import number_theory.catalan.determinants.FixedCanonicalBaseModRow11
import number_theory.catalan.determinants.FixedCanonicalBaseModRow12
import number_theory.catalan.determinants.FixedCanonicalBaseModRow13
import number_theory.catalan.determinants.FixedCanonicalBaseModRow14
import number_theory.catalan.determinants.FixedCanonicalBaseModRow15
import number_theory.catalan.determinants.FixedCanonicalBaseModRow16
import number_theory.catalan.determinants.FixedCanonicalBaseModRow17
import number_theory.catalan.determinants.FixedCanonicalBaseModRow18
import number_theory.catalan.determinants.FixedCanonicalBaseModRow19
import number_theory.catalan.determinants.FixedCanonicalBaseModRow2
import number_theory.catalan.determinants.FixedCanonicalBaseModRow20
import number_theory.catalan.determinants.FixedCanonicalBaseModRow21
import number_theory.catalan.determinants.FixedCanonicalBaseModRow22
import number_theory.catalan.determinants.FixedCanonicalBaseModRow23
import number_theory.catalan.determinants.FixedCanonicalBaseModRow24
import number_theory.catalan.determinants.FixedCanonicalBaseModRow25
import number_theory.catalan.determinants.FixedCanonicalBaseModRow26
import number_theory.catalan.determinants.FixedCanonicalBaseModRow27
import number_theory.catalan.determinants.FixedCanonicalBaseModRow28
import number_theory.catalan.determinants.FixedCanonicalBaseModRow29
import number_theory.catalan.determinants.FixedCanonicalBaseModRow3
import number_theory.catalan.determinants.FixedCanonicalBaseModRow30
import number_theory.catalan.determinants.FixedCanonicalBaseModRow31
import number_theory.catalan.determinants.FixedCanonicalBaseModRow32
import number_theory.catalan.determinants.FixedCanonicalBaseModRow33
import number_theory.catalan.determinants.FixedCanonicalBaseModRow34
import number_theory.catalan.determinants.FixedCanonicalBaseModRow35
import number_theory.catalan.determinants.FixedCanonicalBaseModRow36
import number_theory.catalan.determinants.FixedCanonicalBaseModRow37
import number_theory.catalan.determinants.FixedCanonicalBaseModRow38
import number_theory.catalan.determinants.FixedCanonicalBaseModRow39
import number_theory.catalan.determinants.FixedCanonicalBaseModRow4
import number_theory.catalan.determinants.FixedCanonicalBaseModRow40
import number_theory.catalan.determinants.FixedCanonicalBaseModRow41
import number_theory.catalan.determinants.FixedCanonicalBaseModRow42
import number_theory.catalan.determinants.FixedCanonicalBaseModRow43
import number_theory.catalan.determinants.FixedCanonicalBaseModRow44
import number_theory.catalan.determinants.FixedCanonicalBaseModRow45
import number_theory.catalan.determinants.FixedCanonicalBaseModRow46
import number_theory.catalan.determinants.FixedCanonicalBaseModRow47
import number_theory.catalan.determinants.FixedCanonicalBaseModRow48
import number_theory.catalan.determinants.FixedCanonicalBaseModRow5
import number_theory.catalan.determinants.FixedCanonicalBaseModRow6
import number_theory.catalan.determinants.FixedCanonicalBaseModRow7
import number_theory.catalan.determinants.FixedCanonicalBaseModRow8
import number_theory.catalan.determinants.FixedCanonicalBaseModRow9

namespace OAI

section

noncomputable section
namespace InternalCatalan

theorem fixedIntegerBaseCanonical_mod_eq (r : Fin 49) (k : Fin 48) :
    (fixedIntegerBaseCanonical r k : ZMod 101) = fixedLiteralBaseMod r k := by
  fin_cases r
  · exact fixedIntegerBaseCanonical_mod_row_0 k
  · exact fixedIntegerBaseCanonical_mod_row_1 k
  · exact fixedIntegerBaseCanonical_mod_row_2 k
  · exact fixedIntegerBaseCanonical_mod_row_3 k
  · exact fixedIntegerBaseCanonical_mod_row_4 k
  · exact fixedIntegerBaseCanonical_mod_row_5 k
  · exact fixedIntegerBaseCanonical_mod_row_6 k
  · exact fixedIntegerBaseCanonical_mod_row_7 k
  · exact fixedIntegerBaseCanonical_mod_row_8 k
  · exact fixedIntegerBaseCanonical_mod_row_9 k
  · exact fixedIntegerBaseCanonical_mod_row_10 k
  · exact fixedIntegerBaseCanonical_mod_row_11 k
  · exact fixedIntegerBaseCanonical_mod_row_12 k
  · exact fixedIntegerBaseCanonical_mod_row_13 k
  · exact fixedIntegerBaseCanonical_mod_row_14 k
  · exact fixedIntegerBaseCanonical_mod_row_15 k
  · exact fixedIntegerBaseCanonical_mod_row_16 k
  · exact fixedIntegerBaseCanonical_mod_row_17 k
  · exact fixedIntegerBaseCanonical_mod_row_18 k
  · exact fixedIntegerBaseCanonical_mod_row_19 k
  · exact fixedIntegerBaseCanonical_mod_row_20 k
  · exact fixedIntegerBaseCanonical_mod_row_21 k
  · exact fixedIntegerBaseCanonical_mod_row_22 k
  · exact fixedIntegerBaseCanonical_mod_row_23 k
  · exact fixedIntegerBaseCanonical_mod_row_24 k
  · exact fixedIntegerBaseCanonical_mod_row_25 k
  · exact fixedIntegerBaseCanonical_mod_row_26 k
  · exact fixedIntegerBaseCanonical_mod_row_27 k
  · exact fixedIntegerBaseCanonical_mod_row_28 k
  · exact fixedIntegerBaseCanonical_mod_row_29 k
  · exact fixedIntegerBaseCanonical_mod_row_30 k
  · exact fixedIntegerBaseCanonical_mod_row_31 k
  · exact fixedIntegerBaseCanonical_mod_row_32 k
  · exact fixedIntegerBaseCanonical_mod_row_33 k
  · exact fixedIntegerBaseCanonical_mod_row_34 k
  · exact fixedIntegerBaseCanonical_mod_row_35 k
  · exact fixedIntegerBaseCanonical_mod_row_36 k
  · exact fixedIntegerBaseCanonical_mod_row_37 k
  · exact fixedIntegerBaseCanonical_mod_row_38 k
  · exact fixedIntegerBaseCanonical_mod_row_39 k
  · exact fixedIntegerBaseCanonical_mod_row_40 k
  · exact fixedIntegerBaseCanonical_mod_row_41 k
  · exact fixedIntegerBaseCanonical_mod_row_42 k
  · exact fixedIntegerBaseCanonical_mod_row_43 k
  · exact fixedIntegerBaseCanonical_mod_row_44 k
  · exact fixedIntegerBaseCanonical_mod_row_45 k
  · exact fixedIntegerBaseCanonical_mod_row_46 k
  · exact fixedIntegerBaseCanonical_mod_row_47 k
  · exact fixedIntegerBaseCanonical_mod_row_48 k

end InternalCatalan

end

end

end OAI
