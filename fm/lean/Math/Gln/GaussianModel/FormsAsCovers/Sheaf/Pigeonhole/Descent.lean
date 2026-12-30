import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.CodeChoice
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Rays

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open scoped Pointwise Polynomial

variable {K F I β : Type} [OpField K] [OpField F] [Fintype β] {ε : ℝ} {W : Set F} {n : ℕ}

theorem exists_hom (U : Ultrafilter I) [GaussianFoundations.Unbounded (U : Filter I)] (φ : K →ₒ F) : ∃ i : Power K U →ₒ Power F U, ∀ {b a}, Rep b a → Rep (φ <| b ·) (i a) := by
  have lift {b} {a : Power K U} (h : Rep b a) : ∃ y : Power F U, Rep (φ <| b ·) y :=
    ⟨_, Lies.of h.1 fun g e => funext fun ω => (map_smul φ ..).symm.trans (congrArg φ (congrFun e ω)), rfl⟩
  choose b r using exists_rep (R := K) (U := U)
  choose i h using fun a => lift (r a)
  have k {c a} (s : Rep c a) : Rep (φ <| c ·) (i a) := by
    obtain ⟨y, k⟩ := lift s
    rwa [← (k.eq_iff (h a)).2 (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [← map_sub] using (s.sub (r a)).tendsto))]
  have e {c a y} (s : Rep c a) (t : Rep (φ <| c ·) y) : i a = y := ((k s).eq_iff t).2 (by simp)
  exact ⟨⟨.mk' ⟨⟨i, e .one (by simpa using .one)⟩, fun x y => e ((r x).mul (r y)) (by simpa using (h x).mul (h y))⟩
    fun x y => e ((r x).add (r y)) (by simpa using (h x).add (h y)), fun g x => e ((r x).smul g) (by simpa using! (h x).smul g), rank_ringHom _⟩, k⟩

theorem exists_lift {A B : Type} [Ring A] [Ring B] (φ : B →+* A) (σ : A[X]) {p : B → Prop} (z : p 0) (h : ∀ k, ∃ b, φ b = σ.coeff k ∧ p b) :
    ∃ τ : B[X], τ.map φ = σ ∧ τ.natDegree ≤ σ.natDegree ∧ ∀ k, p (τ.coeff k) := by
  choose b e m using h
  refine ⟨∑ k ∈ σ.support, .monomial k (b k), by simpa [Polynomial.map_sum, e] using σ.as_sum_support.symm,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k m => (Polynomial.natDegree_monomial_le _).trans (σ.le_natDegree_of_mem_supp k m), fun k => ?_⟩
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split; exacts [m k, z]

variable (F) in
def families (U : Ultrafilter I) : Subring ((I → F) × Power F U) where
  carrier := {x | Rep x.1 x.2}
  mul_mem' := Rep.mul
  one_mem' := Rep.one
  add_mem' := Rep.add
  zero_mem' := Rep.zero
  neg_mem' h := by simpa using! Rep.zero.sub h

variable [Consts K F] [Algebra ℚ K] (P : Zero.Points K F)

attribute [local instance] Zero.Points.unbounded

abbrev points : Points K F :=
  { Ω := Power K P.W, Ω' := Power F P.W, algebra := algebraAlong ℚ (Power.diag P.W), j := _, p := P.p, generic := P.generic,
    i := (exists_hom P.W (emb K F)).choose, ρ := Power.diag P.W }

variable {P}

theorem exists_family {x y} (h : (points P).Comb W x y) : ∃ f, Rep f y ∧ (f, x) ∈ P.span W ∧ ∀ ω, f ω ∈ Submodule.span Kᵐᵒᵖ W := by
  induction h with
  | zero => exact ⟨0, .zero, zero_mem _, fun _ => zero_mem _⟩
  | add _ _ a b =>
    obtain ⟨g, p, q, r⟩ := b; obtain ⟨f, a, b, c⟩ := a
    exact ⟨_, a.add p, add_mem b q, fun ω => add_mem (c ω) (r ω)⟩
  | term a m =>
    obtain ⟨b, r⟩ := exists_rep (R := K) a
    exact ⟨_, (Rep.const _).mul ((exists_hom P.W (emb K F)).choose_spec r), P.mem_span m r, fun ω => Submodule.smul_mem _ (MulOpposite.op (b ω)) (Submodule.subset_span m)⟩

theorem sharp (h : P.Sees W (2 + Fintype.card β) n (ε / 2)) (p : 0 < (n : ℝ)) (q : 0 < ε) : (points P).Sharp β W n ε := by
  have this {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → κ → _} {y : ι → κ → _} (l : Fintype.card ι + Fintype.card κ ≤ 2 + Fintype.card β)
      (c : ∀ i j, (points P).Comb W (x i j) (y i j)) : |Mx.rk (.of y) - (∑ v ∈ .range n, Mx.rk (.of (x · · v))) / n| ≤ ε / 2 := by
    choose f r m _ using fun i j => exists_family (c i j)
    exact le_of_tendsto ((Rep.tendsto_rk r).sub_const _).abs (by simpa using h f x (.range n) l m (by simp))
  refine ⟨fun c l => ?_, fun {x y} c l => ?_⟩
  · have := (abs_le.1 (this (ι := Unit) (κ := Unit) (by simp) fun _ _ => c)).1
    simp only [Mx.rk_unit, Matrix.of_apply, rkOf_field, Finset.sum_range] at this
    linarith [(le_div_iff₀ p).2 l]
  have k : ∑ v ∈ .range n, Mx.rk (.of (x · · v)) ≤ n := (Finset.sum_le_sum fun v m => l v (Finset.mem_range.1 m)).trans (by simp)
  linarith [(abs_le.1 (this (by simp) c)).2, (div_le_one p).2 k]

theorem exists_of_matched {η : ℝ} (hη : 0 < η) {D R z : ℕ} {d : β → F[X]} (h : (points P).Matched W D R ε z d) :
    ∃ T z₀ Λ σ, Near (.id F) R z ε η T z₀ d (emb K F ∘ Λ) σ ∧ (Λ ⫫ fun i k => (d i).coeff k) ∧
      ∀ b, (σ b).natDegree ≤ D ∧ ∀ k, (σ b).coeff k ∈ Submodule.span Kᵐᵒᵖ W := by
  obtain ⟨T, z₀, Λ, σ, near, off, ok⟩ := h
  let φ : families F P.W →+* Power F P.W := (RingHom.snd ..).comp (families F P.W).subtype
  let ψ (ω : P.I) : families F P.W →+* F := (Pi.evalRingHom _ ω).comp ((RingHom.fst ..).comp (families F P.W).subtype)
  obtain ⟨c, e, e'⟩ : ∃ c : F →+* families F P.W, φ.comp c = (Power.diag P.W).toRingHom ∧ ∀ ω, (ψ ω).comp c = .id F :=
    ⟨((Pi.constRingHom P.I F).prod (Power.diag P.W).toRingHom).codRestrict (families F P.W) fun x => Rep.const x, RingHom.ext fun _ => rfl, fun _ => RingHom.ext fun _ => rfl⟩
  obtain ⟨S, cS, off, on⟩ := off.exists_countable
  have (b : Bool) : ∃ (x : families F P.W) (L : P.I → K), φ x = (points P).i (Λ b) ∧ (∀ ω, ψ ω x = emb K F (L ω)) ∧ Lies Sᶜ L := by
    obtain ⟨L, r⟩ := exists_rep (R := K) (U := P.W) (Λ b)
    obtain ⟨g, e, l⟩ := (off.apply b).exists_copy cS r.1
    exact ⟨⟨(fun ω => emb K F (g • L ω), (points P).i (Λ b)), (exists_hom P.W (emb K F)).choose_spec (e ▸ r.smul g)⟩, g • L, rfl, fun _ => rfl, l⟩
  choose x L p q off using this
  choose τ lim deg span using fun s => exists_lift φ (σ s) (p := fun x => ∀ ω, ψ ω x ∈ Submodule.span Kᵐᵒᵖ W) (by simp) fun k =>
    let ⟨_, h⟩ := (ok s).2 k; let ⟨f, r, _, m⟩ := exists_family h; ⟨⟨(f, (σ s).coeff k), r⟩, rfl, m⟩
  have lim' := near_limit (φ := φ) (ψ := ψ) (l := P.W.toFilter) (R := R) (Z := z) (ε := ε) (T := T) (z₀ := z₀) (d := fun i => (d i).map c) (Λ := x) (σ := τ)
    fun a => Rep.tendsto_rk (a := fun i j => (a i j).1.1) (s := fun i j => (a i j).1.2) fun i j => (a i j).2
  clear_value φ ψ
  obtain ⟨ω, near⟩ := (lim'.1 (near_map.1 (by simp only [lim, p, Polynomial.map_map, e]; exact near)) η hη).exists
  replace near := near_map.2 near
  simp only [Polynomial.map_map, e', Polynomial.map_id, q] at near
  exact ⟨T, z₀, (L · ω), _, near, Lies.apart (lies_pi.2 fun b => (off b).apply ω) on disjoint_compl_left,
    fun s => ⟨Polynomial.natDegree_map_le.trans ((deg s).trans (ok s).1), fun k => by rw [Polynomial.coeff_map]; exact span s k ω⟩⟩

theorem exists_near (k : ℝ) (e a Z : ℕ) (β : Type) [Fintype β] (hε : 0 < ε) (le : ε ≤ 1) : ∃ l R : ℕ, ∀ J ≥ R, ∃ z ≥ Z * J,
    ∀ {K F : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [Algebra ℚ K] {μ δ η : ℝ} (r : Ray K F e μ δ) {N : Set F} {d : β → F[X]},
      RamanujanBound.HardWith (lin K) k → 1 ≤ μ → δ ≤ ε / 8 → N.Finite → (∀ (i : Option β) k, (i.elim 1 d).coeff k ∈ N) →
      excess K (((l * a : ℕ) + 2) ^ e * μ) (tens (power N l) r.prod) ∅ ≤ δ → 0 < η → ∃ g T z₀ Λ σ,
        Near (.id F) R z ε η T z₀ (fun i => (d i).map (moveHom g)) (emb K F ∘ Λ) σ ∧ (Λ ⫫ fun i k => ((d i).map (moveHom g)).coeff k) ∧
          ∀ b, (σ b).natDegree ≤ ⌊ε * J⌋₊ ∧ ∀ k, (σ b).coeff k ∈ Submodule.span Kᵐᵒᵖ (od '' r.prod) := by
  obtain ⟨l, C, hC, blocks⟩ := exists_block (2 + Fintype.card (Option β)) (half_pos hε) e a
  obtain ⟨R, matched⟩ := Points.exists_matched k e Z β hC hε le
  refine ⟨2 ^ l, R, fun J big => (matched J big).imp fun z => And.imp_right fun matched K F _ _ _ _ _ μ δ η r N d hard hμ hδ fin mem few hη => ?_⟩
  obtain ⟨P⟩ : Nonempty (Zero.Points K F) := inferInstance
  have p := excess_nonneg.trans few
  have m0 : 0 < μ / 2 ^ (e * l) := by positivity
  obtain ⟨b, n, lo, hi, few, sees⟩ := blocks P r p hμ (by linarith) fin (by simpa using mem none 0) few
  let g := (site b).trans GaussianFoundations.TestsBoundedBy.even
  obtain ⟨T, z₀, Λ, σ, near, off, ok⟩ := exists_of_matched hη <| matched (P := points P) (block r p l b) (d := fun i => (d i).map (moveHom g)) hard m0 hδ lo hi few ((fin.image _).image _)
    (sep_ev r p _).symm (fun i k => ⟨_, ⟨_, mem i k, rfl⟩, (move_move' ..).trans ((Polynomial.coeff_map (moveHom g) k).symm.trans (by cases i <;> simp))⟩)
    (sharp sees (m0.trans_le lo) hε)
  exact ⟨g, T, z₀, Λ, σ, near, off, fun s => ⟨(ok s).1, fun k =>
    Submodule.span_mono (fun x m => let ⟨_, n, m⟩ := mem_block r p m; image_mono (r.subset_prod (n.map slot_injective)) m) ((ok s).2 k)⟩⟩

end FormsAsCovers.Sheaf.Pigeon
