import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Main

theorem SteinbergRankThree.Descent.Tower.Axioms.hasTowers {K L : RankTwoForms.Ground} (a : Axioms K) (f : K.Hom L) : HasTowers L := RankTwoForms.Origin₃.hasTowers ⟨K, f, a⟩
