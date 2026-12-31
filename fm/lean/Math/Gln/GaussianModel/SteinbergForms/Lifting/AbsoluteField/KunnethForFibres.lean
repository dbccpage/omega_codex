import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.PathModules
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.KunnethFormula

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass MeasureTheory Descent SteinbergForms.Legs Filter
open RankTwoForms (ValuedField IsScalingEmbedding ValuedPow)
open RankTwoForms.ValuedField (test)

variable {k K N N' : Lin} [Tensor K] [ValuedField K] [Tensor N] [Complete N] [Tensor N'] [Complete N'] {n : ℕ} [NeZero n] {V : Set Site}

def IsLimit (f : SitedFieldEmbedding N K) (W : ValuedPow (hyperfilter ℕ) 1 K) {ι : Type} [Finite ι] (Y : W.K.Sub ι) : Prop := ∃ X : ℕ → N.Sub ι, (W.lim fun m => f (X m)) = Y

theorem Frames.exists_units [Tensor k] [Complete k] [IsRich k] {c : SitedFieldEmbedding k K} (h : IsTrivialValuationOn c) (X : Frames K n) (count : V.Countable) :
    ∃ u : X.Units, Disjoint u.sites V ∧ ∀ a p q, ∃ Y, c Y = (IntegralOperators.val ((u.get a).u p q)).graph := by
  obtain ⟨φ, e⟩ := exists_const h
  choose u units o using fun a => exists_units_off (k := k) (Fin (X.dim a)) (count.union X.countable)
  choose S l s o using fun a p q => On.exists_countable (o a p q)
  have d := Set.subset_compl_iff_disjoint_right.1 (Set.iUnion_subset fun a => Set.iUnion₂_subset (l a))
  have graph b : c b.graph = (IntegralOperators.val (φ b)).graph := by simp [e]
  exact ⟨⟨⋃ a, ⋃ p, ⋃ q, S a p q, fun a => ⟨(φ <| u a · ·), fun _ _ _ _ => by simp [← map_mul, (units a).mul, apply_ite φ], by rw [← map_sum, (units a).sum, map_one],
    fun p q => mem_onSites.2 (graph _ ▸ c.on (On.mono (o a p q) (Set.subset_iUnion_of_subset a (Set.subset_iUnion₂ (s := S a) p q))))⟩, by simp [s], d.mono_right le_sup_right⟩,
      d.mono_right le_sup_left, fun _ _ _ => ⟨_, graph _⟩⟩

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E] {𝔰 : Scope C E}
  {𝓜 : SteinbergForms.Model 𝔰} {e : 𝔾c → ℝ} (B : Basis 𝓜 e) (i : SitedFieldEmbedding B.K N) (f : SitedFieldEmbedding N K)

theorem exists_terms [𝓜.S.Smooth] [IsRich N] {y : Cyc (FieldUltrapower B.𝒰 N) 𝓜.v.toGround} {v} (b : y.IsBundle ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) v) (h : y.Valid V) :
    ∃ t : Terms B i V, t.toCyc = y ∧ t.size = v :=
  let ⟨X, _, o, e⟩ := exists_ultralimit_on h.on; ⟨⟨y, X, v, b, e, fun m => h.at' (o m)⟩, rfl, rfl⟩

structure Copies where
  (N' Ω : Lin)
  [tensor : Tensor N']
  [complete : Complete N']
  [tensor' : Tensor Ω]
  [valued : ValuedField Ω]
  incl : SitedFieldEmbedding N' Ω
  const : SitedFieldEmbedding B.k N'
  emb : ℕ → SitedFieldEmbedding N N'
  tame : ∃ c : SitedFieldEmbedding B.k N, Tame c f
  tame' : Tame const incl
  test_eq (r : ℕ) {ι κ : Type} [Finite ι] [Finite κ] (m : GaussianFoundations.Mat ι κ) (X : N.Sub ι) : ∀ θ > 0, test θ m (incl (emb r X)) = test θ m (f X)
  row : IsRow B const fun r => (emb r).comp i

attribute [instance] Copies.tensor Copies.complete Copies.tensor' Copies.valued

variable {B i f} (Γ : Copies B i f) (W : ValuedPow (hyperfilter ℕ) 1 K)
include Γ

theorem Copies.exists_grid : ∃ (K₁ : Lin) (_ : Tensor K₁) (_ : ValuedField K₁) (u : SitedFieldEmbedding K₁ W.K) (d : SitedFieldEmbedding N K₁), IsScalingEmbedding u 1 ∧
    (∀ {ι : Type} [Finite ι] (X : N.Sub ι), W.diag one_pos (f X) = u (d X)) ∧ (∀ {ι : Type} [Finite ι] {Y : W.K.Sub ι}, IsLimit f W Y → u.range Y) ∧
      Nonempty (Grid B (d.comp i)) := by
  obtain ⟨⟨L⟩, ⟨L'⟩⟩ := And.intro (Γ.tame.elim fun _ t => t.nonempty) Γ.tame'.nonempty
  obtain ⟨u, s, eq⟩ := L.exists_map (f' := .id K) ⟨W.K, W.point, W.surjective, fun m X _ _ p => by simpa using W.tendsto_test m X p⟩ f fun _ _ _ _ => rfl
  obtain ⟨⟨d, p, -⟩, d', q, t⟩ := And.intro L.exists_diag L'.exists_diag
  choose σ scales lim using fun r => L.exists_map L' (Γ.emb r) (Γ.test_eq r)
  refine ⟨L.K, _, _, u, d, s, fun X => by rw [p, eq]; rfl, fun ⟨X, e⟩ => ⟨_, trivial, (eq X).trans e⟩, ⟨L'.K, σ, d'.comp Γ.const, scales, Γ.tame'.flat L' q,
    fun θ p _ _ _ _ m X => (t m _ θ p).trans (Γ.tame'.trivialValuation p m X), ?_⟩⟩
  convert (isRow_comp d').2 Γ.row using 2
  exact SitedFieldEmbedding.ext fun _ _ _ => (congrArg (σ _ ·) (p _)).trans ((lim ..).trans (q _).symm)

omit Γ in
theorem Grid.frames [𝓜.S.Smooth] [IsRich N] {K₁ K' : Lin} [Tensor K₁] [ValuedField K₁] [Tensor K'] [ValuedField K'] {d : SitedFieldEmbedding N K₁} (G : Grid B (d.comp i))
    {τ : SitedFieldEmbedding K K'} {σ : SitedFieldEmbedding K₁ K'} (valued : IsScalingEmbedding τ 1) (scales : IsScalingEmbedding σ 1) (same : ∀ {ι : Type} [Finite ι] (X : N.Sub ι), τ (f X) = σ (d X))
    {k : SitedFieldEmbedding B.k N} (triv : IsTrivialValuationOn (f.comp k)) {D : ∀ {ι : Type} [Finite ι], K'.Sub ι → Prop} (lim : ∀ {ι : Type} [Finite ι] {Y : K'.Sub ι}, D Y → σ.range Y)
    (q : ℚ →+* IntegralOperators K) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) {X : Bool → Frames K n} {U : Bool → Set Site}
    (p : ∀ c, (X c).Path (U c) (ground B (f.comp i))) (rat : ∀ c, (X c).IsRational τ D (U c) (p c).rel) (count : V.Countable)
    (off : ∀ c, Disjoint (U c ∪ (p c).sites) V) (apart : Disjoint (U true ∪ (p true).sites) (U false ∪ (p false).sites)) {y : Fin B.r → Terms B i V}
    (basis : ∀ a, (y a).toCyc = (B.y a).map (.uprod B.𝒰 fun _ => i)) : ∃ z : Bool → Fin B.r → ℝ,
      (∀ c (y' : Terms B i V), (p c).One B.𝒰 e (threshold 𝓜.S (max (p true).size (p false).size) (p c).path.length y'.size) y'.toCyc (f <| y'.term ·)
        (∑ a, ∑ b, z c a * B.matrix⁻¹ a b * Cyc.pair ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) e y'.toCyc (y b).toCyc)) ∧
      ∀ R : Frames.Box X, R.Two B.𝒰 e (threshold₂ 𝓜.S (max (p true).size (p false).size) (p true).path.length (p false).path.length) (p true) (p false)
        (∑ a, ∑ b, z true a * B.matrix⁻¹ a b * z false b) := by
  have ints : Nonempty (ℚ →+* IntegralOperators K₁) := (exists_const (j := d.comp k) fun θ p _ _ _ _ m X => by
    rw [← triv p m X, ← mul_one θ, ← scales.test_eq m _ p, ← valued.test_eq m _ p]; exact congrArg _ (same _).symm).elim fun φ _ => (rat_of_emb (f.comp k) q).map φ.comp
  obtain ⟨Z, z, v, le⟩ := Site.exists_large ((Site.eventually_subset count).and (eventually_all.2 fun c =>
    Site.eventually_subset ((p c).countable.union (Cycle.countable_sitesOf ((p c).stop :: (p c).path)))))
  obtain ⟨u, two, h⟩ : ∃ u : ∀ c, (X c).Units, Disjoint (u false).sites (u true).sites ∧ ∀ c, Disjoint (u c).sites Z ∧
      ∀ a p q, ∃ Y, f Y = (IntegralOperators.val (((u c).get a).u p q)).graph := by
    obtain ⟨u, a, b⟩ := (X true).exists_units triv z
    obtain ⟨v, c, d⟩ := (X false).exists_units triv (z.union u.countable)
    exact ⟨Bool.rec v u, c.mono_right le_sup_right, Bool.forall_bool.2 ⟨⟨c.mono_right le_sup_left, fun a p q => (d a p q).imp' (k ·) fun _ => id⟩, a, 
      fun a p q => (b a p q).imp' (k ·) fun _ => id⟩⟩
  have new c k := (h c).1.mono_right (le k)
  have ex c := Frames.IsRational.exists_twin (σ₁ := σ) ((rat c).imp fun _ => Exists.imp fun _ k => ⟨k.1, k.2.1, fun a b s m => lim (k.2.2.1 a b s m), (lim <| k.2.2.2 ·)⟩)
    valued scales (u c) (fun a p q => ((h c).2 a p q).elim fun Y e => e ▸ ⟨_, trivial, (same Y).symm⟩) (p c).countable (p c).subset
      ((new c c).mono_right le_sup_left) fun a => ((p c).le a).trans inf_le_left
  choose T sites iso using ex
  choose source s using fun c a => iso c a _ List.mem_cons_self
  choose rel r using fun c a => iso c a ((p c).rel a) (by simp)
  have far : Disjoint ((T true).sites ∪ (p true).sites) ((T false).sites ∪ (p false).sites) := by
    simp only [sites, Set.union_right_comm (U _) (u _).sites]; exact (apart.union_right (new ..).symm).union_left ((new ..).union_right two.symm)
  have sub c : (u c).factor.sites ⊆ (T c).sites := sites c ▸ Set.union_subset_union_left _ (p c).subset
  have path c : Disjoint (u c).sites (p c).sites := (new c c).mono_right le_sup_right
  have own c : Disjoint (T c).sites (p c).sites := sites c ▸ (p c).isPath.disjoint.union_left (path c)
  have plain c : Disjoint ((T c).sites ∪ (p c).sites) V := by rw [sites, Set.union_right_comm]; exact (off c).union_left ((h c).1.mono_right v)
  have both := far.mono ((sub _).trans le_sup_left) ((sub _).trans le_sup_left)
  obtain ⟨z, one, two⟩ := G.packed (τ := .of valued) (u := .of scales) (f := f) (R := Frames.both u q both) (s := fun c => (p c).stem (u c))
    (v := max (p true).size (p false).size) int symm same ⟨T, fun a b z => by
      have k := far.mono (Set.subset_union_left) Set.subset_union_left
      cases a <;> cases b; exacts [(z rfl).elim, k.symm, k, (z rfl).elim], ints⟩
    (fun c => ⟨source c, rel c, fun a => ⟨s c a, r c a⟩, { (p c).fits (u c) (path c) with path := ((p c).fits (u c) (path c)).path.mono (by cases c <;> simp) },
      sub c, own c, ⟨τ.on_iff, σ.on_iff⟩, fun _ => same _⟩) (fun c => (p c).has (u c) q (path c))
    (fun c l => have t := (p c).isTwig (I := ℕ) (u c) (path c) l; sites c ▸ { t with path := t.path.mono (by cases c <;> simp) }) count plain far basis
  exact ⟨z, fun c y => (p c).one (u c) q (path c) (one c y) (fun m => (y.valid m).map f) count ((plain c).mono_left ((sub c).trans le_sup_left)), fun R =>
    R.two u q both (.mono_left (Set.union_subset_union (sub _) (sub _)) (((own _).union_right (far.mono le_sup_left le_sup_right)).union_left
      ((far.symm.mono le_sup_left le_sup_right).union_right (own _)))) two⟩

theorem Copies.kunneth_diag [𝓜.S.Smooth] [IsRich N] (q : ℚ →+* IntegralOperators K) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) {X : Bool → Frames K n} {U : Bool → Set Site}
    (p : ∀ c, (X c).Path (U c) (ground B (f.comp i))) (rat : ∀ c, (X c).IsRational (W.diag one_pos) (IsLimit f W) (U c) (p c).rel) (count : V.Countable)
    (off : ∀ c, Disjoint (U c ∪ (p c).sites) V) (apart : Disjoint (U true ∪ (p true).sites) (U false ∪ (p false).sites)) {y : Fin B.r → Terms B i V}
    (basis : ∀ a, (y a).toCyc = (B.y a).map (.uprod B.𝒰 fun _ => i)) : ∃ z : Bool → Fin B.r → ℝ,
      (∀ c (y' : Terms B i V), (p c).One B.𝒰 e (threshold 𝓜.S (max (p true).size (p false).size) (p c).path.length y'.size) y'.toCyc (f <| y'.term ·)
        (∑ a, ∑ b, z c a * B.matrix⁻¹ a b * Cyc.pair ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) e y'.toCyc (y b).toCyc)) ∧
      ∀ R : Frames.Box X, R.Two B.𝒰 e (threshold₂ 𝓜.S (max (p true).size (p false).size) (p true).path.length (p false).path.length) (p true) (p false)
        (∑ a, ∑ b, z true a * B.matrix⁻¹ a b * z false b) :=
  let ⟨_, _, _, _, _, scales, same, lim, ⟨G⟩⟩ := Γ.exists_grid W
  G.frames (W.isScalingEmbedding₂ one_pos) scales same Γ.tame.choose_spec.trivialValuation lim q int symm p rat count off apart basis

theorem Copies.kunneth [𝓜.S.Smooth] [IsRich N] (q : ℚ →+* IntegralOperators W.K) (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) {X : Bool → Frames W.K n} {U : Bool → Set Site}
    (p : ∀ c, (X c).Path (U c) (ground B (((W.diag one_pos).comp f).comp i)))
    (rat : ∀ c, (X c).IsRational (.id _) (IsLimit f W) (U c) (p c).rel) (count : V.Countable)
    (off : ∀ c, Disjoint (U c ∪ (p c).sites) V) (apart : Disjoint (U true ∪ (p true).sites) (U false ∪ (p false).sites)) {y : Fin B.r → Terms B i V}
    (basis : ∀ a, (y a).toCyc = (B.y a).map (.uprod B.𝒰 fun _ => i)) : ∃ z : Bool → Fin B.r → ℝ,
      (∀ c (y' : Terms B i V), (p c).One B.𝒰 e (threshold 𝓜.S (max (p true).size (p false).size) (p c).path.length y'.size) y'.toCyc (fun m => W.diag one_pos (f (y'.term m)))
        (∑ a, ∑ b, z c a * B.matrix⁻¹ a b * Cyc.pair ((udiag B.𝒰 N).compPartialFieldEmb (ground B i)) e y'.toCyc (y b).toCyc)) ∧
      ∀ R : Frames.Box X, R.Two B.𝒰 e (threshold₂ 𝓜.S (max (p true).size (p false).size) (p true).path.length (p false).path.length) (p true) (p false)
        (∑ a, ∑ b, z true a * B.matrix⁻¹ a b * z false b) :=
  let ⟨_, _, _, _, _, scales, same, lim, ⟨G⟩⟩ := Γ.exists_grid W
  let ⟨k, t⟩ := Γ.tame
  G.frames (f := (W.diag one_pos).comp f) (τ := .id _) (k := k) ⟨one_pos, fun _ _ _ => by rw [mul_one]; rfl⟩ scales same
    (fun _ z _ _ _ _ m X => ((W.isScalingEmbedding₂ one_pos).test_eq m _ z).trans (t.trivialValuation (by simpa) m X)) lim q int symm p rat count off apart basis

end SteinbergForms.Lifting.Field
