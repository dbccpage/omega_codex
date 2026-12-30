import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.ExactSequences
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.StandardIsogenyData
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Exactness
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MeasureTheory
open scoped NNReal
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {B J I P Γ H ι : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H} {G G' : Type*} [AddCommMonoid G] [AddCommMonoid G'] [LinearOrder ι]
  {p : Polarisation P Γ} {j k : Cocycle σ P Γ} {ρ τ : σ → H → P → ℝ≥0}

section
variable [IsFoliation P Γ H]

variable (L) in
def raising (a : LatticeDegree σ P Γ H) : AddSubgroup L.End := ⟨⟨⟨{Φ | L.Raises Φ a.cocycle a.weight}, .add⟩, .zero a.isFair_twist.near⟩, .neg⟩

theorem hasDeg_raising {Φ : L.End} {e} : HasDeg (raising L) Φ e ↔ L.Raises Φ e.cocycle e.weight :=
  ⟨fun h => mul_one Φ ▸ h.mem (a := 0) (s := 1) Label.Raises.one (zero_add e), fun m a _ n => by rw [add_comm]; exact m.mul n⟩

theorem hasDeg_lat (h : IsGood p j ρ) {Φ} {e : LatticeDegree σ P Γ H} (r : L.Raises Φ e.cocycle e.weight) :
    HasDeg (fun a : LatticeDegree σ P Γ H => L.lat (j * a.cocycle) (ρ * a.weight)) Φ e := fun a _ m => by
  simpa [mul_assoc] using r.lat (h.mul a.isFair_twist).near m

theorem isNet_lat (h : IsGood p j ρ) {q : ι → L.End} (e : IsNefApproximable k τ) (c : ∀ a b, Commute (q a) (q b)) (r : ∀ a, L.Raises (q a) k τ)
    (x : ∀ {j ρ}, IsGood p j ρ → KosExact q fun S => L.lat (j * k ^ S.card) (ρ * τ ^ S.card)) :
    IsNet (fun a : LatticeDegree σ P Γ H => L.lat (j * a.cocycle) (ρ * a.weight)) q (.mk e) :=
  ⟨c, fun _ => hasDeg_lat h (r _), fun a => kosExact_end.2 (by simpa [mul_assoc] using x (h.mul a.isFair_twist))⟩

end
variable [Tate]

theorem Over.exists_standard {F : Class K} (W : Over F Tate.t) (h : ∀ g : K.Map Unit Unit, F g.graph → Divisible 0 g) :
    ∃ D : TwistData₂ K (Fin 2) Unit, D.IsStandard := W.exists_standard_of h fun _ => exists_diffuse K

theorem isNet_system [IsLamination P Γ H] [Fintype ι] {d} {f : ι → Clˣ → Cl} (k : IsSystem d f) (u : Character P Γ) (h : IsGood p j ρ) :
    IsNet (fun a : LatticeDegree σ P Γ H => L.lat (j * a.cocycle) (ρ * a.weight)) (fun a => L.fineMul u (f a)) (.mk (u.isFair_character d)) :=
  isNet_lat h _ (fun _ _ => Jets.commute_fine_fine ..) (fun a => (k.theta a).raises L u) (k.exact L u)

def smoothDeg [Fintype B] (y : B → Character P Γ) : (B → ℕ) →+ LatticeDegree σ P Γ H :=
  (Fintype.linearCombination ℕ fun b => LatticeDegree.mk ((y b).isFair_character 1)).toAddMonoidHom

theorem smoothDeg_congr [Fintype B] (y : B → Character P Γ) (n) : letI a : LatticeDegree σ P Γ H := smoothDeg y n
    (∏ b, (y b).cocycle (n b)).Same a.cocycle ∧ Akin (∏ b, (y b).weight (n b)) a.weight := by
  simp only [smoothDeg, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply]
  induction (Finset.univ : Finset B) using Finset.cons_induction with
  | empty => exact ⟨.refl _, .refl _⟩
  | cons b S _ i =>
    simp only [Finset.prod_cons, Finset.sum_cons, LatticeDegree.cocycle_add, LatticeDegree.weight_add]
    exact ⟨.mul (by simpa using (y b).cocycle_nat_mul (n b) 1) i.1, .mul (by simpa using (y b).weight_nat_mul (n b) 1) i.2⟩

namespace TwistData₂
variable {D : TwistData₂ K B J} {y : B → Character P Γ}

variable (y) in
theorem fits [IsLamination P Γ H] (o : ∀ k, Disjoint (D.sites k) L.allSites) (h : IsGood p j ρ) :
    D.Fits L y (fun a : LatticeDegree σ P Γ H => L.lat (j * a.cocycle) (ρ * a.weight)) fun b => .mk ((y b).isFair_character 1) where
  avoid := o
  left k l := hasDeg_lat h (by simpa using Label.raises_left (L := L) (t := 0) ⟨_, k, Set.disjoint_iUnion_left.2 o⟩ (by simpa))
  net b := by simpa [finePoint_x] using isNet_system (L := L) Tate.isSystem (y b) h
  deg b := hasDeg_lat h ((Tate.isTheta.raises L (y b)).congr (by simpa using (y b).cocycle_nat_mul 2 1) (by simpa using (y b).weight_nat_mul 2 1))
  finite _ := dim_ne_top_of_le (L.dim_sections_ne_top _) (Submodule.span_le.2 fun _ m => m.1)

theorem raises_z [IsFoliation P Γ H] (o : ∀ k, Disjoint (D.sites k) L.allSites) (j k) :
    letI e : LatticeDegree σ P Γ H := 2 • (.mk ((y (D.pencil j).a).isFair_character 1) + .mk ((y (D.pencil j).b).isFair_character 1))
    L.Raises (D.z L.toJets (y ·) j k) e.cocycle e.weight := by
  let d (b) : LatticeDegree σ P Γ H := .mk ((y b).isFair_character 1)
  have l {k} (a : integralOperatorsOn K (D.sites k)) : HasDeg (raising L) (L.left a.1) 0 :=
    hasDeg_raising.2 (by simpa using Label.raises_left (L := L) (t := 0) ⟨_, a.2.1, o k⟩ (by simpa using a.2.2))
  have x (b k) : HasDeg (raising L) (L.fineMul (y b) fun w => (Tate.point w).x k) (d b) :=
    hasDeg_raising.2 (by simpa [d] using (Tate.isSystem.theta k).raises L (y b))
  have p (b) := HasDeg.point (φ := leftOn L.toJets (off_chart o (.inl b))) (ι := L.fineHom (y b).isFn) (Q := gaussPoint) l (x b 0) (x b 1)
    (D.lift b le_rfl) (D.pencil j).flavour
  simp only [← point_eq y o] at p
  have ⟨a₀, a₁, a⟩ := p (D.pencil j).a
  have ⟨b₀, b₁, b⟩ := p (D.pencil j).b
  have i := ((l (k := .inr j) ⟨D.i, D.on_i.mono (by simp), D.norm_i⟩).pow (D.pencil j).n).cast (smul_zero _)
  have m := HasDeg.segre (Q := (D.point L.toJets (y ·) (D.pencil j).b (D.pencil j).flavour).turn (L.left D.i ^ (D.pencil j).n)) a₀ a₁ a b₀ (i.const_mul b₁) b
  exact hasDeg_raising.1 ((m 0 k).add ((l ⟨_, (D.diffuse j).on_sites, (D.diffuse j).norm_le⟩).const_mul (m 1 k)))

theorem Fits.comp {T : G → Submodule (UnitBallSubring₆ K) L.Fun} {d d'} (h : D.Fits L y T d) (f : G' →+ G) (e : ∀ b, f (d' b) = d b) :
    D.Fits L y (fun a => T (f a)) d' :=
  ⟨h.avoid, fun o l _ _ m => (h.left o l).mem m (by simp), fun b => ⟨(h.net b).1, fun k _ _ m => ((h.net b).2 k).mem m (by simp [e]),
    fun a => by simpa [e] using (h.net b).3 (f a)⟩, fun b _ _ m => (h.deg b).mem m (by simp [e]), fun _ => h.finite _⟩

theorem fits_bot (o : ∀ k, Disjoint (D.sites k) L.allSites) (d : B → G) : D.Fits L y ⊥ d :=
  ⟨o, fun _ _ => .bot, fun _ => .bot (by simp [finePoint_x, Jets.commute_fine_fine]), fun _ => .bot, by simp⟩

variable {D : TwistData₂ K (Fin 2) Unit} (X : D.toTwist.Setup L I)

theorem setup_eqn (a b) : X.eqn a b = (D.copies X.copy X.apart ()).eqn L.toJets (fun b => X.y b.1 b.2) (a, b) :=
  (D.exists_symbols.choose_spec.choose_spec L.toJets X.copy X.apart (fun b => X.y b.1 b.2) a (fun _ => (X.y ..).isFn)
    ((X.avoid a).mono_right Set.subset_union_right) b).1

theorem setup_pencil : X.pencil = (D.copies X.copy X.apart ()).z L.toJets fun b => X.y b.1 b.2 := funext₂ fun a b =>
  (D.exists_symbols.choose_spec.choose_spec L.toJets X.copy X.apart (fun b => X.y b.1 b.2) a (fun _ => (X.y ..).isFn)
    ((X.avoid a).mono_right Set.subset_union_right) b).2

theorem setup_twist : X.twist = (D.copies X.copy X.apart ()).twist L.toJets fun b => X.y b.1 b.2 := by
  ext N c : 2; simp only [Twist.Setup.twist, Twist.Setup.solutions, setup_eqn, setup_pencil, twist, solutions, iInf_prod]; rfl

theorem setup_avoid : ∀ k, Disjoint ((D.copies X.copy X.apart ()).sites k) L.allSites := by
  rintro (b | a) <;> exact (X.avoid _).mono_left (Set.image_mono (Set.subset_iUnion ..))

theorem setup_deg (d : I × Fin 2 → G) (a) :
    d ((D.copies X.copy X.apart ()).pencil a).a + d ((D.copies X.copy X.apart ()).pencil a).b = d (a, 0) + d (a, 1) :=
  (by simp [add_comm] : ∀ b c, b ≠ c → d (a, b) + d (a, c) = d (a, 0) + d (a, 1)) _ _ (D.pencil ()).ne

variable [Fintype I]

theorem setup_margin (d : I × Fin 2 → G) : (D.copies X.copy X.apart ()).margin d = ∑ b, 6 • d b := by
  simp only [margin, setup_deg, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]; congr! 1; module

variable [IsLamination P Γ H]

theorem setup_lat (j ρ) (a : LatticeDegree σ P Γ H) : X.lat (j * a.cocycle) (ρ * a.weight) =
    letI b := a + (D.copies X.copy X.apart ()).margin fun b => .mk ((X.y b.1 b.2).isFair_character 1)
    (D.copies X.copy X.apart ()).twist L.toJets (fun b => X.y b.1 b.2) (L.lat (j * b.cocycle) (ρ * b.weight)) := by
  have := smoothDeg_congr (σ := σ) (H := H) (fun b : I × Fin 2 => X.y b.1 b.2) fun _ => 6
  simp only [Fintype.prod_prod_type] at this
  simp only [← setup_twist, setup_margin, LatticeDegree.cocycle_add, LatticeDegree.weight_add, ← mul_assoc]
  exact congrArg X.twist (Label.lat_congr (.mul (.refl _) this.1) (.mul (.refl _) this.2))

theorem setup_net [Fintype ι] (h : IsGood p j ρ) {q : ι → L.End} {e : IsNefApproximable k τ}
    (n : IsNet (fun a : LatticeDegree σ P Γ H => L.lat (j * a.cocycle) (ρ * a.weight)) q (.mk e))
    (o : ∀ i, (D.copies X.copy X.apart ()).Commutes L (fun b => X.y b.1 b.2) (q i)) (c) :
    KosExact q fun S => X.lat (j * k ^ S.card) (ρ * τ ^ S.card) c := by
  have := kosExact_end.1 (((fits _ (setup_avoid X) h).twist_net n o c).exact 0)
  simp only [← setup_lat] at this; simpa using this

theorem setup_system [Fintype ι] {d} {f : ι → Clˣ → Cl} (k : IsSystem d f) (u : Character P Γ) (h : IsGood p j ρ) (c) :
    KosExact (fun a => L.fineMul u (f a)) fun S => X.lat (j * u.cocycle d ^ S.card) (ρ * u.weight d ^ S.card) c :=
  setup_net X h (isNet_system k u h) (fun _ => commutes_fine _ (setup_avoid X) ..) c

theorem koszul_exact_section_lattices (W : BasePointFreeSections P Γ H) (h : IsGood p j ρ) {w} (l : 0 < w) (c) :
    KosExact (fun k => (W.sect k).scalar L.toCuts w) fun S => X.lat (j * W.line.cocycle w ^ S.card) (ρ * W.line.weight w ^ S.card) c :=
  setup_net X h (isNet_lat h (W.nef_line.isFair_of_nef w) (fun _ _ => by apply Sect.commute <;> exact l) (fun a => W.line_sect a ▸ (W.sect a).raises L l) (W.exact_pow L · l))
    (fun _ => .of_scalar (fun _ => Sect.commute_fine _ l _) fun _ o => Sect.commute_left _ l ⟨_, o, Set.disjoint_iUnion_left.2 (setup_avoid X)⟩) c

theorem setup_raises (a b) : L.Raises (X.pencil a b) (∏ k, (X.y a k).cocycle 2) (∏ k, (X.y a k).weight 2) := by
  have := raises_z (y := fun b => X.y b.1 b.2) (setup_avoid X) a b
  rw [setup_deg X fun b => LatticeDegree.mk ((X.y b.1 b.2).isFair_character 1), ← setup_pencil, smul_add, LatticeDegree.cocycle_add, LatticeDegree.weight_add] at this
  simp only [Fin.prod_univ_two]
  exact this.congr (.mul (by simpa using ((X.y a 0).cocycle_nat_mul 2 1).symm) (by simpa using ((X.y a 1).cocycle_nat_mul 2 1).symm))
    (.mul (by simpa using ((X.y a 0).weight_nat_mul 2 1).symm) (by simpa using ((X.y a 1).weight_nat_mul 2 1).symm))

variable (D)

theorem regular : D.toTwist.Regular := fun _ _ _ _ _ _ _ _ _ _ _ _ _ X =>
  ⟨setup_pencil X ▸ fun _ _ => (commutes_z _ (setup_avoid X) ..).z, ⟨2, setup_raises X⟩, fun W c h => koszul_exact_section_lattices X W h one_pos c, fun a c h => by
    have := (fits (fun b : _ × _ => X.y b.1 b.2) (setup_avoid X) h).twist_pencil 0 a c
    simp only [← setup_lat, ← setup_pencil] at this; simpa using this⟩

theorem exact : D.toTwist.Exact := fun _ _ _ I _ _ _ _ _ _ _ _ L X => by
  classical
  have e : (D.toTwist.margin : I × Fin 2 → ℕ) = 0 + (D.copies X.copy X.apart ()).margin (Pi.single · 1) := by
    ext; simp [setup_margin, Pi.single_apply]
  refine ⟨fun T => (D.copies X.copy X.apart ()).Fits L (fun b => X.y b.1 b.2) T (Pi.single · 1), fits_bot (setup_avoid X) _, fun h => ?_, Fits.sup,
    fun c h k i => ?_, fun c h k i => ?_⟩
  · convert (fits (fun b : _ × _ => X.y b.1 b.2) (setup_avoid X) h).comp (d' := (Pi.single · 1)) (smoothDeg fun b : _ × _ => X.y b.1 b.2)
      (by simp [smoothDeg]) using 2
    exact Label.lat_congr (.mul (.refl _) (smoothDeg_congr ..).1) (.mul (.refl _) (smoothDeg_congr ..).2)
  · rw [e, setup_twist]; exact h.twist_sup k i 0 c
  · rw [e, setup_twist]; exact h.twist_inf k i 0 c

end TwistData₂
end SteinbergRankThree.Isogeny
