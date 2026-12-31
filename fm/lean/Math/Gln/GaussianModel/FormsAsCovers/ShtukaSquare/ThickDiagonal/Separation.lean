import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.LongProducts
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Faithful
import Gln.GaussianModel.AllRanks.Variety.Shtukas

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology
open QuaternionForms hiding red ulim
open Grand.Variety (late ev od)

theorem exists_unit_mem {K F : Type} [OpField K] [OpField F] [Variety.Consts K F] [Variety.Serves K F] {Z : Submodule Kᵐᵒᵖ F} {x : F} (ne : x ≠ 0)
    (left : ∀ c, Variety.emb K F c * x ∈ Z) : ∃ y ∈ Z, IsUnit y := by
  have this (n : ℕ) : ∃ y ∈ Z, min 1 (n * ‖x‖) ≤ ‖y‖ := by
    induction n with
    | zero => exact ⟨0, Z.zero_mem, by simp⟩
    | succ n i =>
      obtain ⟨y, m, i⟩ := i
      obtain ⟨w, reg⟩ := OpField.regular y
      have idem : y * w * (y * w) = y * w := by rw [← mul_assoc, reg]
      obtain ⟨c, e⟩ := Variety.exists_rank_mul_const K (1 - y * w) x
      obtain ⟨z, s, d⟩ := Variety.exists_sample K (Set.toFinite {y, Variety.emb K F c * x})
      obtain ⟨⟨u, a⟩, v, b⟩ : z ∣ y ∧ z ∣ Variety.emb K F c * x := by simpa using d
      refine ⟨z, Submodule.span_le.2 (Set.pair_subset m (left c)) s, ?_⟩
      have := rank_mul_le_left ((1 - y * w) * z) v
      rw [mul_assoc, ← b, ← mul_assoc, e, rank_one_sub_mul idem (y := u * w) (by rw [← mul_assoc, ← a]), rank_one_sub idem, rank_mul_quasi reg] at this
      have := norm_nonneg x
      push_cast; grind
  obtain ⟨n, l⟩ := exists_nat_ge (1 / ‖x‖)
  exact (this n).imp fun y h => ⟨h.1, isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm ((le_min le_rfl ((div_le_iff₀ (norm_pos_iff.2 ne)).1 l)).trans h.2))⟩

theorem norm_ringHom {K F : Type} [OpField K] [OpField F] (φ : K →+* F) (a : K) : ‖φ a‖ = ‖a‖ := Variety.norm_hom φ a

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {A A' B : Set (Label n)} {θ ε : ℝ} {h h' : Label n}

omit [NeZero n] in
@[simp] theorem graph_translate (h : Label n) (a : Op (Sht (matrices L) n)) : (translate h a).graph = Sht.act _ h.1 a.graph := by simp [translate]

omit [NeZero n] in
@[simp] theorem translate_one (a : Op (Sht (matrices L) n)) : translate (1 : Label n) a = a := Op.graph_inj.1 (by simp)

theorem eventually_translate (h : Label n) (a : Op (Sht (matrices L) n)) (p : 0 < ε) : ∀ᶠ g in 𝓝 h, ‖translate h a - translate g a‖ ≤ ε := by
  have : Continuous fun g : Label n => Sht.act (matrices L) g.1 a.graph := (Sht.continuous_act a.graph).comp (continuous_subtype_val.subtype_mk (·.2.1))
  refine (Metric.tendsto_nhds.1 (this.tendsto h) ε p).mono fun g l => ?_
  rw [dist_comm, ← graph_translate, ← graph_translate, Op.dist_graph] at l; linarith

theorem exists_isUnit_sub (ne : ¬Contact.Trivial L (h⁻¹ * h').1) : ∃ a : Op (Sht (matrices L) n), IsUnit (translate h a - translate h' a) := by
  obtain ⟨a, ne⟩ : ∃ a : Op (Sht (matrices L) n), translate h a - translate h' a ≠ 0 := by
    contrapose! ne; intro X
    obtain ⟨a, -, rfl, -⟩ := Op.exists_proj (exists_isCompl X).choose_spec
    have : Sht.act _ h.1 a.range = Sht.act _ h'.1 a.range := by simpa [translate] using congrArg Op.range (sub_eq_zero.1 (ne a))
    rw [Subgroup.coe_mul, ← Sht.act_act _ h⁻¹.2.1 h'.2.1, ← this]; simp
  have const (h : Label n) (c) : translate h (Variety.emb (Sht.Ground L n) _ c) = Variety.emb _ (Op (Sht (matrices L) n)) c := Op.graph_inj.1 <| by
    obtain ⟨C, -, e⟩ := (Sht.consts (matrices L) n).incl_mem c.graph
    rw [graph_translate, show (Variety.emb _ (Op (Sht (matrices L) n)) c).graph = Sht.const _ n C from (graph_ofFEmb _ c).trans e.symm, Sht.act_const]
  let δ : Op (Sht (matrices L) n) →ₗ[(Sht.Ground L n)ᵐᵒᵖ] Op (Sht (matrices L) n) :=
    ⟨⟨fun a => translate h a - translate h' a, fun _ _ => by simp only [map_add]; abel⟩, fun c a => by simp [const, sub_mul]⟩
  obtain ⟨_, ⟨b, rfl⟩, u⟩ := exists_unit_mem (Z := δ.range) ne fun c => ⟨Variety.emb _ _ c * a, by simp [δ, const, mul_sub]⟩
  exact ⟨b, u⟩

theorem Pair.congruence (P : Pair L n) (a : Op (Sht (matrices L) n)) (p : 0 < ε) :
    ∃ θ > 0, ∀ h, ∃ A ∈ 𝓝 h, P.Nearly A θ ε (P.fst (P.fam (translate h a)) - P.snd (P.fam a)) := by
  obtain ⟨θ, pos, near⟩ := Contact.matrix_congruence a (half_pos p)
  refine ⟨θ, pos, fun h => ⟨_, eventually_translate h a (half_pos p), ?_⟩⟩
  have graph (a) : (toOp _ (P.fixed a)).graph = P.emb a.graph := by simp [Pair.fixed]
  convert (Pair.nearly_mk (a := fun _ => P.y (P.fixed (translate h a)) - P.x (P.fixed a))).2 fun δ q => .of_forall fun _ =>
    Pair.Vanishes.mono (θ := θ) (ε := ε) (fun E _ z g m c => ?_) (sub_le_self θ q.le) (le_add_of_nonneg_right q.le) using 1
  · exact (congrArg₂ _ (UltraPower.map_mk ..) (UltraPower.map_mk ..)).trans (map_sub ..).symm
  have := (near E _ _ c.near).le
  rw [show Contact.value _ a = z (P.y (P.fixed (translate g a))) from (toOp E).injective (Op.graph_inj.1 (by
      simpa [Contact.graph_value, graph] using linEmb_graph (z.comp P.y) (P.fixed (translate g a)))),
    show Contact.value _ a = z (P.x (P.fixed a)) from (toOp E).injective (Op.graph_inj.1 (by
      simpa [Contact.graph_value, graph] using linEmb_graph (z.comp P.x) (P.fixed a)))] at this
  grw [map_sub, ← sub_add_sub_cancel _ (z (P.y (P.fixed (translate g a)))), rks_add_le, this, rks_le_rank, ← map_sub, ← map_sub, ← map_sub, z.rank_map,
    P.y.rank_map, norm_ringHom]
  linarith [m.out]

namespace Square
variable {S : Square L n} {f g σ σ' : S.R} {D D' : ℝ × ℝ} {s : S.R₁} {t : ℝ}

namespace IsDenom

protected theorem one : S.IsDenom 0 1 := ⟨S.one_mem, 1, S.poly.one_mem, one_mul _⟩

protected theorem mul : S.IsDenom D σ → S.IsDenom D' σ' → S.IsDenom (D + D') (σ * σ')
  | ⟨m, τ, p, e⟩, ⟨m', τ', p', e'⟩ => ⟨S.mul_mem m m', _, S.poly.mul_mem p' p, by rw [mul_assoc, ← mul_assoc τ, e, one_mul, e']⟩

theorem copy (γ : 𝔖) : S.IsDenom D σ → S.IsDenom D (γ • σ)
  | ⟨m, _, p, e⟩ => ⟨S.copy_mem γ m, _, Pair.copy_poly γ p, by rw [← smul_mul', e, smul_one]⟩

protected theorem move (h : S.IsDenom D σ) (J) : S.IsDenom D (move J σ) := let ⟨γ, e⟩ := exists_move_eq J σ; e ▸ h.copy γ
theorem fst (m : s ∈ S.sec₁ t) (u : IsUnit s) : S.IsDenom (t, 0) (S.fst s) := ⟨m.1, _, Pair.fst_mem u.unit⁻¹.1, by simp [← map_mul]⟩
theorem snd (m : s ∈ S.sec₁ t) (u : IsUnit s) : S.IsDenom (0, t) (S.snd s) := ⟨m.2, _, Pair.snd_mem u.unit⁻¹.1, by simp [← map_mul]⟩

protected theorem theta (p : 0 ≤ D) : S.IsDenom D (S.theta D) := by
  simpa [theta] using (fst (S.Θ_mem p.1) (S.Θ.val_isUnit _)).mul (snd (S.Θ_mem p.2) (S.Θ.val_isUnit _))

end IsDenom

variable (S) in
def IsRatio (f : S.R) : Prop := ∀ ε > 0, ∃ D ≥ 0, ∃ σ, S.IsDenom D σ ∧ f ⫫ σ ∧ ∃ q ∈ S.sec D, ‖f * σ - q‖ ≤ ε

namespace IsRatio

theorem apart (h : S.IsRatio f) (p : 0 < ε) {α : Type} [MulAction 𝔖 α] [Nominal α] (z : α) :
    ∃ D ≥ 0, ∃ σ, S.IsDenom D σ ∧ σ ⫫ (f, z) ∧ ∃ q ∈ S.sec D, ‖f * σ - q‖ ≤ ε := by
  obtain ⟨D, pos, σ, d, a, q, m, l⟩ := h ε p
  obtain ⟨γ, k⟩ := exists_apart_copy σ (f, z)
  obtain ⟨γ', x, y⟩ := a.exists_glue (g := 1) (h := γ) (by simpa using (apart_prod.1 k).1.symm)
  rw [one_smul] at x
  exact ⟨D, pos, _, d.copy γ, k, _, S.copy_mem γ' m, by rwa [← y, ← x, ← smul_mul', ← smul_sub, rank_smul]⟩

protected theorem sub (h : S.IsRatio f) (k : S.IsRatio g) : S.IsRatio (f - g) := fun ε p => by
  obtain ⟨D, pos, σ, d, a, q, m, l⟩ := h.apart (half_pos p) g
  obtain ⟨D', pos', σ', d', a', q', m', l'⟩ := k.apart (half_pos p) (f, σ)
  refine ⟨_, add_nonneg pos pos', _, d.mul d', by apart!, q * σ' - q' * σ, sub_mem (S.mul_mem m d'.mem) (add_comm D D' ▸ S.mul_mem m' d.mem), ?_⟩
  have c : σ' * σ = σ * σ' := (show σ' ⫫ σ by apart!).comm
  grw [show (f - g) * (σ * σ') - (q * σ' - q' * σ) = (f * σ - q) * σ' - (g * σ' - q') * σ by simp only [sub_mul, mul_assoc, c]; abel,
    norm_sub_le, rank_mul_le_left, rank_mul_le_left, l, l', add_halves]

protected theorem mul (h : S.IsRatio f) (k : S.IsRatio g) : S.IsRatio (f * g) := fun ε p => by
  obtain ⟨D', pos', σ', d', a', q', m', l'⟩ := k.apart (half_pos p) f
  obtain ⟨D, pos, σ, d, a, q, m, l⟩ := h.apart (half_pos p) (g, σ', q')
  refine ⟨_, add_nonneg pos' pos, _, d'.mul d, by apart!, q * q', add_comm D D' ▸ S.mul_mem m m', ?_⟩
  have c : σ * q' = q' * σ := (show σ ⫫ q' by apart!).comm
  grw [show f * g * (σ' * σ) - q * q' = f * (g * σ' - q') * σ + (f * σ - q) * q' by simp only [sub_mul, mul_sub, mul_assoc, c]; abel,
    norm_add_le, rank_mul_le_left, rank_mul_le_right, rank_mul_le_left, l, l', add_halves]

theorem of_fixed (h : S.HasRatios) (φ : S.R₁ →ₒ S.R) (D : ℝ → ℝ × ℝ) (pos : ∀ t ≥ 0, 0 ≤ D t) (mem : ∀ t, ∀ s ∈ S.sec₁ t, φ s ∈ S.sec (D t))
    (poly : ∀ s, φ s ∈ S.poly) (a) : S.IsRatio (φ (S.fam a)) := fun ε p => by
  obtain ⟨t, pt, σ, mσ, q, mq, u, l⟩ := h a ε p
  obtain ⟨γ, e : ev (S.fam a) = _⟩ := exists_move_eq TestsBoundedBy.even (S.fam a)
  have d : S.IsDenom (D t) (φ σ) := ⟨mem t σ mσ, _, poly u.unit⁻¹.1, by simp [← map_mul]⟩
  rw [eq_inv_smul_iff.2 e.symm, map_smul]
  refine ⟨_, pos t pt, γ⁻¹ • φ (od σ), .copy _ (Variety.map_oddEmbedding φ σ ▸ d.move _), .smul _ (by simpa using Variety.evenEmbedding_apart_oddEmbedding ..), _, S.copy_mem γ⁻¹ (mem t q mq), ?_⟩
  rwa [← smul_mul', ← smul_sub, rank_smul, ← map_mul, ← map_sub, φ.rank_map]

theorem fst (h : S.HasRatios) (a) : S.IsRatio (S.fst (S.fam a)) := of_fixed h _ (·, 0) (fun _ p => ⟨p, le_rfl⟩) (fun _ _ => And.left) Pair.fst_mem a
theorem snd (h : S.HasRatios) (a) : S.IsRatio (S.snd (S.fam a)) := of_fixed h _ (0, ·) (fun _ p => ⟨le_rfl, p⟩) (fun _ _ => And.right) Pair.snd_mem a

end IsRatio

variable (S) in
def Separated (θ : ℝ) (A A' : Set (Label n)) : Prop := ∃ D ≥ 0, ∃ f ∈ S.eqns A θ D, ∃ g ∈ S.eqns A' θ D, S.IsDenom D (f + g)

theorem Separated.symm : S.Separated θ A A' → S.Separated θ A' A
  | ⟨D, p, f, x, g, y, d⟩ => ⟨D, p, g, y, f, x, add_comm f g ▸ d⟩

theorem Separated.union {B' : Set (Label n)} : S.Separated θ A A' → S.Separated θ B B' → S.Separated θ (A ∪ B) (A' ∩ B')
  | ⟨_, p, f, x, g, y, d⟩, ⟨_, p', f', x', g', y', d'⟩ => ⟨_, add_nonneg p p', f * f',
    ⟨S.mul_mem x.1 x'.1, (x.2.mul_right (S.poly_mem x'.1)).union (x'.2.mul_left (S.poly_mem x.1))⟩, f * g' + g * (f' + g'),
    ⟨add_mem (S.mul_mem x.1 y'.1) (S.mul_mem y.1 d'.mem), by
      simpa using ((y'.2.mul_left (S.poly_mem x.1)).subset Set.inter_subset_right).add ((y.2.mul_right (S.poly_mem d'.mem)).subset Set.inter_subset_left)⟩,
    by convert d.mul d' using 1; noncomm_ring⟩

theorem Separated.mono {B' : Set (Label n)} (a : B ⊆ A) (b : B' ⊆ A') : S.Separated θ A A' → S.Separated θ B B'
  | ⟨D, p, f, x, g, y, d⟩ => ⟨D, p, f, ⟨x.1, x.2.subset a⟩, g, ⟨y.1, y.2.subset b⟩, d⟩

theorem Separated.empty : S.Separated θ ∅ A := ⟨0, le_rfl, 1, ⟨S.one_mem, .empty⟩, 0, ⟨zero_mem _, .of_norm (by simp)⟩, by simpa using .one⟩

theorem separated_near (ratios : S.HasRatios) (ne : ¬Contact.Trivial L (h⁻¹ * h').1) (θ) : ∃ A ∈ 𝓝 h, ∃ A' ∈ 𝓝 h', S.Separated θ A A' := by
  obtain ⟨a, u⟩ := exists_isUnit_sub ne
  obtain ⟨b, inv⟩ := u.exists_left_inv
  have p := half_pos (Real.exp_pos (-4 - 1))
  obtain ⟨θ₀, pos, near⟩ := S.congruence a p
  obtain ⟨A, nA, x⟩ := near h; obtain ⟨A', nA', y⟩ := near h'
  replace x := x.mul_left (Pair.fst_mem (S.fam b)); replace y := (y.mul_left (Pair.fst_mem (S.fam b))).neg
  obtain ⟨D, pD, σ, d, -, q, m, l⟩ := (IsRatio.fst ratios b).mul ((IsRatio.fst ratios (translate h a)).sub (.snd ratios a)) _ p
  replace inv := congrArg (fun a => S.fst (S.fam a)) inv
  simp only [map_mul, map_sub, map_one] at inv
  obtain ⟨N, h⟩ := (exists_split (A := A) (A' := A') (f := q) (g := σ - q) (by simpa using d) m pos
    (by simpa using (x.mul_right (S.poly_mem d.mem)).sub (.of_norm l))
    (by convert (y.mul_right (S.poly_mem d.mem)).add (.of_norm l) using 1; exacts [by ring, by linear_combination (norm := noncomm_ring) -inv * σ]) θ).exists
  exact ⟨A, nA, A', nA', _, nsmul_nonneg pD N, h⟩

theorem separated (ratios : S.HasRatios) (c : IsCompact A) (c' : IsCompact A') (ne : ∀ h ∈ A, ∀ h' ∈ A', ¬Contact.Trivial L (h⁻¹ * h').1) (θ) : S.Separated θ A A' := by
  refine c.induction_on (p := (S.Separated θ · A')) .empty (fun _ _ l => .mono l le_rfl) (fun _ _ x y => by simpa using x.union y) fun h m => ?_
  refine c'.induction_on (p := fun B' => ∃ B ∈ 𝓝[A] h, S.Separated θ B B') ⟨_, univ_mem, .symm .empty⟩ (fun _ _ l ⟨B, x, y⟩ => ⟨B, x, y.mono le_rfl l⟩)
    (fun _ _ ⟨_, x, y⟩ ⟨_, x', y'⟩ => ⟨_, inter_mem x x', (y.symm.union y'.symm).symm⟩) fun h' m' => ?_
  obtain ⟨B, x, B', y, s⟩ := separated_near ratios (ne h m h' m') θ
  exact ⟨B', nhdsWithin_le_nhds y, B, nhdsWithin_le_nhds x, s⟩

theorem exists_separated (ratios : S.HasRatios) : ∃ β ∈ 𝓝 (1 : Label n), ∀ A ⊆ β, ∀ A' ⊆ β, IsCompact A → IsCompact A' → Disjoint A A' → ∀ θ, S.Separated θ A A' := by
  have : Tendsto (fun p : Label n × Label n => (p.1⁻¹ * p.2).1) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := nhds_prod_eq (x := (1 : Label n)) (y := (1 : Label n)) ▸
    (continuous_subtype_val.comp (continuous_fst.inv.mul continuous_snd)).tendsto' _ _ (by simp)
  obtain ⟨β, m, h⟩ := eventually_prod_self_iff'.1 (this.eventually (Contact.eventually_faithful L n))
  exact ⟨β, m, fun A l A' l' c c' d => separated ratios c c' fun a x b y t =>
    d.ne_of_mem x y (inv_mul_eq_one.1 (Subtype.ext (h a (l x) b (l' y) (a⁻¹ * b).2.1 t)))⟩

end Square
end FormsAsCovers.Blur.Diagonal
