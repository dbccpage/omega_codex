namespace SpineRational
theorem splitEntry (a b entry : Rat) (hb : b ≠ 0) :
    (a*b)*((1/b)*entry*(1/b)) = (a/b)*entry := by grind
theorem sameGramDetControl : ((1/4:Rat)*(3/4)) = 3/16 := by grind
#print axioms splitEntry
#print axioms sameGramDetControl
end SpineRational