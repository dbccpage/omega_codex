import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ClosedImmersionTensor
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ClassPullback

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {X P : Scheme.{0}} {π : P ⟶ Spec (.of ℤ_[p])} {f : X ⟶ Spec (.of ℤ_[p])} {e : X ⟶ P} {k n : ℕ}

namespace Core

theorem toAA_mk_wittVector (c : PerfectTestObject p) (y : WittVector p c.T) : toPeriodQuotient c k n (WittModKerThetaPow.mk c k y) = AA.mk c k n y := rfl

theorem toAA_map_naturality {c c' : PerfectTestObject p} (u : c ⟶ c') (a : (WittModKerThetaPow p k).obj c) :
    toPeriodQuotient c' k n (((WittModKerThetaPow p k).map u).hom a) = AA.map u k n (toPeriodQuotient c k n a) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (toAA_mk_wittVector c' (WittVector.map u.f.f y)).trans ((AA.map_mk u k n y).symm.trans (congrArg (AA.map u k n) (toAA_mk_wittVector c y).symm))

theorem piece (hk : 0 < k) (h : PerfectTestObject p ⥤ Type) (c : h.Elements) (ε : (WittModKerThetaPow p k).obj c.1) (hε : IsIdempotentElem ε) :
    ∃ (c' : h.Elements) (u : c ⟶ c'), ((WittModKerThetaPow p k).map u.1).hom ε = 1 ∧
      ∀ x, (AA.map u.1 k n).toRingHom x = 0 → toPeriodQuotient c.1 k n ε * x = 0 := by
  obtain ⟨τ, hτ, rfl⟩ := WittModKerThetaPow.idem hk c.1 ε hε
  obtain ⟨c', u, hu, -, -, h'⟩ := exists_piece hk h c τ hτ
  exact ⟨c', u, CoreA.map_eq_one (R := WittModKerThetaPowOver h k) hu, h' n⟩

variable (k) in
def sc (b : Ainf p) (c : PerfectTestObject p) : (WittModKerThetaPow p k).obj c := WittModKerThetaPow.mk c k (WittVector.map c.s b)

theorem sc_map (b : Ainf p) {c c' : PerfectTestObject p} (u : c ⟶ c') : ((WittModKerThetaPow p k).map u).hom (sc k b c) = sc k b c' :=
  congrArg (WittModKerThetaPow.mk c' k) (WittVector.ext fun _ => RingHom.congr_fun u.f.hs _)

theorem smul_eq (b : Ainf p) (c : PerfectTestObject p) (y : AA c k n) : b • y = toPeriodQuotient c k n (sc k b c) * y :=
  (Algebra.smul_def b y).trans (congrArg (· * y) (toAA_mk_wittVector c (WittVector.map c.s b)).symm)

theorem smul_app (b : Ainf p) (c : TestObjectOverScheme (io p) f) (y : ((ab (Ainf p)).obj (FA' f k n)).obj c) :
    (((ab (Ainf p)).map (b • 𝟙 (FA' f k n))).app c).hom y =
      ULift.up (toPeriodQuotient c.1 k n (sc k b c.1) * (show AA c.1 k n from y.down)) :=
  (CoreB.smul_app (FA' f k n) b c y).trans (congrArg ULift.up (smul_eq b c.1 y.down))

theorem smul_alpha (b : Ainf p) {i : ℕ} (y : PerfectRingCohomology.EtaleCohomologyModPower p (EtaleSheafToFunctor.GeometricFibre₂ f (φp p)) i n) :
    @Eq (PeriodSheafCohomology f k i n).X (b • alpha f k i n y) (CoreB.cl (AlgClosureEmbCompletion p)
      ((EtaleSheafToFunctor.w (f := f) (AlgClosureEmbCompletion p) n ≫ uA (pt (io p) f) k n) ≫ (ab (Ainf p)).map (b • 𝟙 (FA' f k n))) y) :=
  (congrArg (fun z => Ext.comp z (Ext.mk₀ ((ab (Ainf p)).map (b • 𝟙 (FA' f k n)))) (add_zero i))
    (CoreB.cl_comp (EtaleSheafToFunctor.w (f := f) (AlgClosureEmbCompletion p) n) (uA (pt (io p) f) k n) y)).trans (CoreB.cl_comp _ _ y)

theorem nu_comp {he : e ≫ π = f} {𝒯 : Tens (WittModKerThetaPowOver (pt (io p) π) k)} {E : Fab (TestObjectOverScheme (io p) π)}
    {w : ClosedSubschemeFunctor he ⋙ E ⟶ (ab (Ainf p)).obj (FA' f k n)} {ν} (h : IsNu he 𝒯 w ν) (b : Ainf p) (t : E ⟶ 𝒯.T.obj E)
    (ht : ∀ c m, (t.app c).hom m = 𝒯.tm E c (sc k b c.1) m) :
    w ≫ (ab (Ainf p)).map (b • 𝟙 (FA' f k n)) = Functor.whiskerLeft (ClosedSubschemeFunctor he) t ≫ ν :=
  NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
    (smul_app b c ((w.app c).hom m)).trans ((h c (sc k b c.1) m).symm.trans
      (congrArg (ν.app c).hom (ht ((ClosedSubschemeFunctor he).obj c) m).symm))))

theorem mu_comp {𝒯 : Tens (WittModKerThetaPowOver (pt (io p) π) k)} {E : Fab (TestObjectOverScheme (io p) π)}
    {w : E ⟶ (ab (Ainf p)).obj (FA' π k n)} {μ} (h : IsMu 𝒯 w μ) (b : Ainf p) (t : E ⟶ 𝒯.T.obj E)
    (ht : ∀ c m, (t.app c).hom m = 𝒯.tm E c (sc k b c.1) m) :
    w ≫ (ab (Ainf p)).map (b • 𝟙 (FA' π k n)) = t ≫ μ :=
  NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
    (smul_app b c ((w.app c).hom m)).trans ((h c (sc k b c.1) m).symm.trans (congrArg (μ.app c).hom (ht c m).symm))))

end Core

theorem exists_nu (hk : 0 < k) (he : e ≫ π = f) (𝒯 : Tens (WittModKerThetaPowOver (pt (io p) π) k)) {E : Fab (TestObjectOverScheme (io p) π)}
    (w : ClosedSubschemeFunctor he ⋙ E ⟶ (ab (Ainf p)).obj (FA' f k n)) : ∃ ν, IsNu he 𝒯 w ν :=
  CoreA.exists_map 𝒯 (ClosedSubschemeFunctor he) w (fun c => AA c.1 k n) (fun _ => AddEquiv.ulift) (fun u => (AA.map u.1 k n).toRingHom)
    (fun u => CoreB.map_down (FA' f k n) u) (fun c => toPeriodQuotient c.1 k n) (fun u a => Core.toAA_map_naturality u.1 a) fun c => Core.piece hk _ c

theorem exists_mu (hk : 0 < k) (𝒯 : Tens (WittModKerThetaPowOver (pt (io p) π) k)) {E : Fab (TestObjectOverScheme (io p) π)}
    (w : E ⟶ (ab (Ainf p)).obj (FA' π k n)) : ∃ μ, IsMu 𝒯 w μ :=
  CoreA.exists_map' 𝒯 w (fun c => AA c.1 k n) (fun _ => AddEquiv.ulift) (fun u => (AA.map u.1 k n).toRingHom)
    (fun u => CoreB.map_down (FA' π k n) u) (fun c => toPeriodQuotient c.1 k n) (fun u a => Core.toAA_map_naturality u.1 a) fun c => Core.piece hk _ c

theorem sum_gysin [IsClosedImmersion e] (hk : 0 < k) (he : e ≫ π = f) {i j m r : ℕ} (hij : i + j = m)
    (x : Fin r → Ext (EtaleCohomologyTheory.one ℤ_[p] (EtaleSheafToFunctor.GeometricFibre₂ π (φp p))) (DirectImageZModPow p (eb he) n) i) (v : Ext (DirectImageZModPow p (eb he) n) (cZ p (EtaleSheafToFunctor.GeometricFibre₂ π (φp p)) n) j)
    (b : Fin r → Ainf p) (h : ∑ l, b l • alpha f k i n (restrictDirectImageClass (eb he) n (x l)) = 0) :
    ∑ l, b l • alpha π k m n ((x l).comp v hij) = 0 := by
  obtain ⟨𝒯⟩ := nonempty_tensor_periodRing hk (pt (io p) π)
  obtain ⟨h1, h2⟩ := 𝒯.preserves (ΦZ π) (onto_phi hk)
  obtain ⟨ν, hν⟩ := exists_nu hk he 𝒯 (wz he k n)
  obtain ⟨μ, hμ⟩ := exists_mu hk 𝒯 (EtaleSheafToFunctor.w (f := π) (AlgClosureEmbCompletion p) n ≫ uA (pt (io p) π) k n)
  choose t ht using fun l => CoreA.exists_section 𝒯 (ΦZ π) (fun c => Core.sc k (b l) c.1) fun u => Core.sc_map (b l) u.1
  have key := CoreB.sum_cl (ClosedPullbackDatum he) (κz p (eb he) n) (ΦZ π ⋙ 𝒯.T) hij t ν μ
    (fun l => (EtaleSheafToFunctor.w (f := f) (AlgClosureEmbCompletion p) n ≫ uA (pt (io p) f) k n) ≫ (ab (Ainf p)).map (b l • 𝟙 (FA' f k n)))
    (fun l => ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm.trans
      (Core.nu_comp hν (b l) ((t l).app _) (ht l _))) (hν.injective hk i) x v
    ((Finset.sum_congr rfl fun l _ => (Core.smul_alpha (b l) (restrictDirectImageClass (eb he) n (x l))).symm).trans h)
  exact (Finset.sum_congr rfl fun l _ => (Core.smul_alpha (b l) ((x l).comp v hij)).trans
    (congrArg (fun w => CoreB.cl (AlgClosureEmbCompletion p) w ((x l).comp v hij)) (Core.mu_comp hμ (b l) ((t l).app _) (ht l _)))).trans key

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
