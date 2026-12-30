import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Coding

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Submodule
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P' Γ' H' I : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁] [IsLamination P₁ Γ₁ H₁]
  [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' H'] [IsLamination P' Γ' H']
  {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L' : Label K P' Γ' H'} {p : Polarisation P Γ} {j k : Cocycle σ P Γ} {ρ θ : σ → H → P → ℝ≥0}

theorem BasePointFreeSections.generate_wide [LeafAction P Γ] (W : BasePointFreeSections P Γ H) (n : (p.line H - W.line).Nef) (h : IsWide p.ω ρ) (e : j.Keeps ρ) (f : IsNefApproximable k θ) {M : ℝ → Submodule (UnitBallSubring₆ K) L.Fun}
    (b : L.lat (j * k) (ρ * θ) ≤ M 0) (s : ∀ t ≥ 0, ∀ w > 0, ∀ c, ∀ x ∈ M t, (W.sect c).scalar L.toCuts w x ∈ M (t + w)) {t} (l : 0 ≤ t) :
    L.lat (j * (W.line.cocycle t * k)) (ρ * (W.line.weight t * θ)) ≤ M t := by
  obtain ⟨ε, w, o⟩ := ((h.eventually p.ample).and self_mem_nhdsWithin).exists
  have g : IsGood p (j * (-p.line H).cocycle ε) (ρ * (-p.line H).weight ε) :=
    IsWide.isGood (by convert w; simp [Line.weight, div_eq_mul_inv]) (e.mul (Line.keeps_weight _ ε))
  replace g := (g.mul (n.isFair_of_nef ε)).mul f
  rw [mul_assoc j, mul_assoc ρ, ← Line.add_cocycle, ← Line.add_weight, show -p.line H + (p.line H - W.line) = -W.line by abel] at g
  have a : j * (-W.line).cocycle ε * k * W.line.cocycle ε = j * k := by rw [mul_right_comm, mul_assoc j, ← Line.add_cocycle]; simp
  have c : ρ * (-W.line).weight ε * θ * W.line.weight ε = ρ * θ := by rw [mul_right_comm, mul_assoc ρ, ← Line.add_weight]; simp
  have := W.generate (L := L) g (M := fun t => M (t - ε)) o (by rwa [a, c, sub_self])
    (fun t l w p c x m => add_sub_right_comm t w ε ▸ s _ (sub_nonneg.2 l) w p c x m) (le_add_of_nonneg_right l)
  rwa [L.lat_congr (.mul (.refl _) (W.line.cocycle_add o.le l)) (.mul (.refl _) (.of_eq (τ := W.line.weight ε * W.line.weight t) (W.line.weight_add o.le l))),
    ← mul_assoc, ← mul_assoc, a, c, add_sub_cancel_left, mul_assoc, mul_assoc, mul_comm k, mul_comm θ] at this

variable [TatePeriod] {N : twists σ P Γ H → Submodule (UnitBallSubring₆ K) L.Fun} {N' : twists σ P' Γ' H' → Submodule (UnitBallSubring₆ K) L'.Fun}

section

variable (h : L.IsFamily N) {μ ν : Line P Γ H} (m : μ.Nef) (n : ν.Nef) (x : twists σ P Γ H)
include h

omit [IsLamination P Γ H] in
theorem _root_.SteinbergRankThree.Lam.Label.IsFamily.span_le {y y' : twists σ P Γ H} {t} (s : y.1.1.Same y'.1.1) (l : ∀ᶠ i in σ.𝒰, ∀ g z, y.1.2 i g z ≤ size t i * y'.1.2 i g z) :
    span (Bop K)ᵐᵒᵖ (N (y * x) : Set L.Fun) ≤ span _ (N (y' * x)) := Submodule.span_le.2 fun _ m => mem_span_iff_deep.2
  ⟨_, h.le_deep (x := y * x) (y := y' * x) (t := t) (s.mul (.refl _)) (l.mono fun _ l g z => (mul_le_mul_left (l g z) _).trans_eq (mul_assoc ..)) m⟩

theorem _root_.SteinbergRankThree.Lam.Label.IsFamily.span_power {k : ℕ} (e : ∀ γ z, μ.factor γ z = ν.factor γ z ^ k) :
    span (Bop K)ᵐᵒᵖ (N (m.twist 1 * x) : Set L.Fun) = span _ (N (n.twist k * x)) := by
  have a {μ ν : Line P Γ H} (m : μ.Nef) (n : ν.Nef) (e : ∀ γ z, μ.factor γ z = ν.factor γ z) :=
    h.span_le x (y := m.twist 1) (y' := n.twist 1) (by simp only [Line.Nef.twist_coe, Line.cocycle_congr e]; exact .refl _) (Line.exists_weight_le e 1).choose_spec
  have w := Line.weight_natCast (σ := σ) (μ := ν) k 1 one_pos
  exact le_antisymm ((a m (n.nsmul k) (by simpa)).trans (h.span_le x (Line.cocycle_natCast k).symm (Eventually.mono w fun _ w g z => (w g z).2)))
    (.trans (h.span_le x (y' := (n.nsmul k).twist 1) (Line.cocycle_natCast k) (Eventually.mono w fun _ w g z => (w g z).1)) (a (n.nsmul k) m (by simp [e])))

theorem _root_.SteinbergRankThree.Lam.Label.IsFamily.scalar_mem {s : Sect P Γ H} (e : s.line = μ) {t w} (p : 0 ≤ t) (q : 0 < w) :
    span (Bop K)ᵐᵒᵖ (N (m.twist t * x) : Set L.Fun) ≤ .comap (s.scalar L.toCuts w) (span _ (N (m.twist (t + w) * x))) := Submodule.span_le.2 fun _ k => by
  refine h.span_le x (y := m.twist t * m.twist w) (y' := m.twist (t + w)) (t := 0) (μ.cocycle_add p q.le).symm
    ((μ.weight_add p q.le).mono fun i h g z => by rw [size_zero, one_mul]; exact (h g z).ge) (subset_span ?_)
  rw [mul_right_comm]; subst e
  exact h.raises (y := m.twist w) (s.raises L q) k

end

omit [IsLamination P Γ H] in
theorem Twist.Setup.twist_span {τ : Twist K} (X : τ.Setup L I) (N : Submodule (UnitBallSubring₆ K) L.Fun) :
    ∀ c, X.twist ((span (Bop K)ᵐᵒᵖ (N : Set L.Fun)).restrictScalars _) c ≤ (span (Bop K)ᵐᵒᵖ (X.twist N c : Set L.Fun)).restrictScalars _ := by
  refine X.twist_le (fun x ⟨m, n⟩ => mem_span_iff_eventually.2 ((mem_span_iff_eventually.1 m).mono fun t m => ?_))
    fun a b c _ m => apply_mem_span ((X.pencil a b).restrictScalars _) m fun _ => X.pencil_mem a b
  rw [X.twist_zero]
  exact ⟨m, X.mem_solutions.2 fun a b => ((X.eqn a b).map_smul _ x).trans (by rw [X.mem_solutions.1 n, smul_zero])⟩

def IsPower [Fintype I] (b : (weights I).nef) (k : ℕ) : Prop := ∀ γ z, b.1.1.1.factor γ z = (polar I (I × Fin 2)).factor γ z ^ k

theorem exists_isPower [Fintype I] (b : (weights I).nef) : ∃ (μ : (weights I).nef) (n k : ℕ) (s : Fin n → _), (weights I).IsNet μ s ∧ IsPower (b + μ) k := by
  obtain ⟨ν, k, n, f⟩ := b.1.1.2.1
  have t : ν.Tame (polar I (I × Fin 2)) := by simpa using (tame_of_mem_powers (ν := b.1.1.1 + ν) ⟨b.2.1.add n, k, f⟩).sub b.1.1.2
  obtain ⟨_, s, e⟩ := (power I).exists_net (μ := ⟨ν, t⟩) n
  exact ⟨⟨_, (weights I).net_nef e⟩, _, k, s, e, f⟩

theorem Pieces.Within.of_power [Fintype I] {V : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] {φ : (weights I).S →+* Module.End (UnitBallSubring₆ K) V} {M A B : Pieces φ}
    (w : M.Within A) (a : A.Exact) (e : B.Exact) (v : B.Within A) (h : ∀ b k, IsPower b k → M.obj b ≤ B.span.obj b) : M.Within (A ⊓ B.span) := by
  suffices M ≤ B.span from w.imp fun t h b => le_inf (h b) ((deep_mono le_rfl (this b)).trans (deep_restrict ..).le)
  intro b x m
  obtain ⟨μ, _, k, s, n, p⟩ := exists_isPower b
  exact a.span.mem e.span v.span_le n (w.span_le b (subset_span m)) fun i =>
    h _ k p (M.act_mem (by rw [AddSubmonoid.coe_add, add_sub_cancel_left]; exact (weights I).net_mem n i) m)

namespace Twist.Over

variable [Fintype I] {τ : Twist K} {X : τ.Over L I} {X₁ : τ.Over L₁ I} {X' : τ.Over L' I} {j₁ : Cocycle σ P₁ Γ₁} {j' : Cocycle σ P' Γ'}
  {ρ₁ : σ → H₁ → P₁ → ℝ≥0} {ρ' : σ → H' → P' → ℝ≥0}

variable (X) in
abbrev ample (t : ℝ) := (X.map.nef (nef_line (polar I (I × Fin 2)))).twist t * X.margin

variable (X) in
theorem span_degree (h : L.IsFamily N) {b k} (f : IsPower b k) : span (Bop K)ᵐᵒᵖ (N (X.degree b) : Set L.Fun) = span _ (N (X.ample k)) :=
  h.span_power _ _ _ fun γ z => f (X.map.hom γ) (X.map.leaf z)

theorem exists_left_le {a} (o : L.Avoids a) (c : X.setup.Central (L.left a)) (j ρ) :
    ∃ s, ∀ b : (weights I).nef, deep s ((X.obj j ρ b).map (restrictScalarsIntegral K _ (L.left a))) ≤ X.obj j ρ b := by
  refine ((tendsto_rpow_atTop_of_base_gt_one _ Torus.one_lt).eventually_ge_atTop ‖a‖).exists.imp fun s k b => ?_
  rw [deep_le_iff, obj_eq_twist, Setup.deep_twist, twistLattice, ← Label.lat_bulk]
  exact map_le_iff_le_comap.2 fun _ => c.twist fun _ => Label.left_mem_lat o k

namespace Coding

variable (C : X.Coding X₁ j ρ j₁ ρ₁) (C' : X'.Coding X₁ j' ρ' j₁ ρ₁) {a : Bop K}

variable (a) in
def genericFibrePreimage (M : Submodule (UnitBallSubring₆ K) L'.Fun) : Submodule (UnitBallSubring₆ K) L.Fun :=
  (((span (Bop K)ᵐᵒᵖ (M : Set L'.Fun)).comap (C'.spread ∘ₗ L₁.left a)).map C.spread).restrictScalars _

theorem mem_genericFibrePreimage {M x} : x ∈ C.genericFibrePreimage C' a M ↔ ∃ y, C'.spread (L₁.left a y) ∈ span (Bop K)ᵐᵒᵖ (M : Set L'.Fun) ∧ C.spread y = x := .rfl

theorem mem_genericFibrePreimage_of_margin {M x} (l : M ≤ twistLattice L' j' ρ' X'.margin) (m : x ∈ twistLattice L j θ X.margin)
    (h : L₁.left a (C.code x) ∈ span (Bop K)ᵐᵒᵖ (M.map C'.code : Set L₁.Fun)) : x ∈ C.genericFibrePreimage C' a M := by
  rw [twistLattice, C.margin_eq] at m; rw [twistLattice, C'.margin_eq] at l
  refine (C.mem_genericFibrePreimage C').2 ⟨_, apply_mem_span (C'.spread.restrictScalars _) h ?_, C.spread_code m.1⟩
  rintro _ ⟨y, k, rfl⟩
  rwa [LinearMap.restrictScalars_apply, C'.spread_code (l k).1]

variable (o : L₁.Avoids a)
include o

theorem lattices_ample_le_fit [LeafAction P Γ] (h : L'.IsFamily N') (n : (p.line H - X.map.line ((polar I (I × Fin 2)).line _)).Nef) (w : IsWide p.ω θ) (k : j.Keeps θ)
    (b : twistLattice L j θ X.margin ≤ C.genericFibrePreimage C' a (N' X'.margin)) {t} (l : 0 ≤ t) : twistLattice L j θ (X.ample t) ≤ C.genericFibrePreimage C' a (N' (X'.ample t)) := by
  obtain ⟨W, e⟩ := nef_line (H := Tr I (I × Fin 2)) (polar I (I × Fin 2))
  have := (X.map.sectionSystem W).generate_wide (L := L) (by rwa [← e] at n) w k (twists.isFair_of_mem_twists X.margin) (M := fun t => C.genericFibrePreimage C' a (N' (X'.ample t))) ?_ ?_ l
  · simpa only [twistLattice, ample, Submonoid.coe_mul, Line.Nef.twist_coe, Prod.fst_mul, Prod.snd_mul, e] using this
  · rwa [show X'.ample 0 = X'.margin from Subtype.ext (by simp)]
  · intro t p v q c _ m
    obtain ⟨x, k, rfl⟩ := (C.mem_genericFibrePreimage C').1 m
    refine (C.mem_genericFibrePreimage C').2 ⟨_, ?_, C.spread_scalar _ x q⟩
    rw [← Module.End.mul_apply, ← (Sect.commute_left _ q o).eq, Module.End.mul_apply, C'.spread_scalar _ _ q]
    exact h.scalar_mem _ _ (s := X'.map.sect (W.sect c)) (by rw [Map.sect_line, W.line_sect, e]) p q k

variable {A : Pieces (M := weights I) ((restrictScalarsIntegral K _).comp X.act)} {A' : Pieces (M := weights I) ((restrictScalarsIntegral K _).comp X'.act)} (h : X.IsTest j ρ N A)
  (h' : X'.IsTest j' ρ' N' A') (c : X₁.setup.Central (L₁.left a)) (l : ∀ k : ℕ, N (X.ample k) ≤ C.genericFibrePreimage C' a (N' (X'.ample k)))
include c l

omit o in
theorem left_mem_power {b k} (f : IsPower b k) {x} (m : x ∈ (C.pieces h).obj b) : L₁.left a x ∈ span (Bop K)ᵐᵒᵖ ((C'.pieces h').obj b : Set L₁.Fun) := by
  rw [pieces_obj] at m ⊢
  refine X₁.setup.twist_span _ _ (c.twist ?_ m)
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨y, n, rfl⟩ := (C.mem_genericFibrePreimage C').1 ((span_le (p := .map C.spread _)).2 (l k) ((X.span_degree h.family f).le (subset_span m)))
  rw [C.code_spread, ← C'.code_spread (L₁.left a y)]
  exact apply_mem_span C'.code ((X'.span_degree h'.family f).ge n) fun _ => mem_map_of_mem

theorem left_le {p} (g : IsGood p j₁ ρ₁) : ∃ t, ∀ b, deep t (((C.pieces h).obj b).map (restrictScalarsIntegral K _ (L₁.left a))) ≤ (X₁.pieces g ⊓ (C'.pieces h').span).obj b := by
  have i : (C.pieces h).Intertwines ((restrictScalarsIntegral K _).comp X₁.act) (restrictScalarsIntegral K _ (L₁.left a)) := fun _ x _ s =>
    LinearMap.congr_fun (X₁.commute_act c (fun s => (s.commute_left one_pos o).symm) s).eq x
  obtain ⟨s, u⟩ := exists_left_le o c j₁ ρ₁
  obtain ⟨t, v⟩ := C.within_top h g
  have w : ((C.pieces h).map i).Within (X₁.pieces g) := ⟨s + t, fun b => by
    rw [← deep_deep]; exact (deep_mono le_rfl ((map_deep ..).ge.trans (map_mono (v b)))).trans (u b)⟩
  exact w.of_power (X₁.exact g) (C'.lattices h').exact (C'.within_top h' g) fun b k f => map_le_iff_le_comap.2 fun _ => C.left_mem_power C' h h' c l f

end Coding
end Twist.Over
end SteinbergRankThree.Bundles
