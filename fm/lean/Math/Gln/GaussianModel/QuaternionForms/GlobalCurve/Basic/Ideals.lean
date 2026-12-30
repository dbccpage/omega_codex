import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries
variable {L E B B' k : Type} [CField L] [OpField E] [OpField k] [NRing B] [NRing B'] {Z : Flow} {c : Const L →ᵣ B} {α : Translations L Z}
  {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {P Q A : Profile Z} {σ τ : Z} {C : Set Z}

theorem Two.serves : (Two.base L).Serves := (entire L).serves.trans (RTensor₂.serves_inl _ (entire L).serves)
instance Two.hasConst : HasConst (Two L) := ⟨_, _, _, Two.serves⟩

theorem Over.one {c : Const L →+* B} {y : Act (Entire L) B} (h : Over c y) : y 1 = 1 := by simpa using h 1 (by simp)

theorem exists_joint {ρ : Act (Entire L) B⟦X⟧} {y : Act (Entire L) B} {δ : Type*} [MulAction 𝔖 δ] {z : δ} (h : Over (fun q => .C (c q)) ρ)
    (k : Over c y) (d : y ⫫ ρ) (p : ρ ⫫ z) (q : y ⫫ z) : ∃ χ, χ ⫫ z ∧ Joint ρ y χ := by
  have e (g : 𝔖) (h : g • y = y) : g • (Series.constHom Unit B).toAct.comp y = (Series.constHom Unit B).toAct.comp y := by simp [h]
  obtain ⟨χ, a, -, l, r⟩ := RTensor₂.exists_act (entire L).ofConst (entire L).ofConst ρ ((Series.constHom Unit B).toAct.comp y)
    (Act.agrees_of_apart (ρ, y) fun a m => (h a (by apart!)).trans (congrArg _ (k a (by apart!)).symm)) (d.of e).symm.commutes p (q.of e)
  obtain ⟨f, o⟩ := exists_frame (χ, ρ, y)
  refine ⟨χ, a, f, fun b m => ?_⟩
  have := o.of_frame m
  exact ⟨l.apply_hom (by apart!) (by apart!), r.apply_hom (by apart!) (Apart.of (by apart!) e).symm⟩

theorem exists_rank_add {c : k →ᵣ B} (s : c.Serves) (a b : B) : ∃ u w, ∀ x : RankType B, min 1 (x.rank a + x.rank b) ≤ x.rank (a + u * b * w) := by
  obtain ⟨u, g⟩ := s.exists_generic (toFinite {a, b}).countable
  obtain ⟨w, h⟩ := s.exists_generic (toFinite {a, c u * b}).countable
  refine ⟨c u, c w, fun x => ?_⟩
  obtain ⟨E, _, x, rfl⟩ := x.exists_eq_type
  obtain ⟨y, e⟩ := OpField.regular (x a)
  have i : x a * y * (x a * y) = x a * y := by rw [← mul_assoc, e]
  have z : (1 - x a * y) * x a = 0 := by simp [sub_mul, e]
  have r := g.rank_mul_of_swaps (x.comp c) (a := 1 - x a * y) (b := x b) fun p m => by
    have l := congrArg x (m.2 a (by simp)); have r := congrArg x (m.2 b (by simp))
    simp only [map_mul, map_smul, NHom.comp_apply] at l r ⊢
    obtain ⟨θ, t⟩ := (m.1.map c).map x
    refine ⟨⟨p.1 • (1 - x a * y) * x (c p.2), ?_⟩, ↑θ⁻¹, by rw [r, ← t]; simp⟩
    rw [mul_one_sub, ← mul_assoc, mul_assoc _ _ (x a), l, ← mul_assoc, ← smul_mul', z]; simp
  obtain ⟨⟨v, p⟩, v', q⟩ := (image_pair x .. ▸ h.map x).row
  simp only [NHom.comp_apply, RankType.rank_type_hom, map_add, map_mul, rank_one_sub i, rank_mul_quasi e] at r p q ⊢
  generalize x a + x (c u) * x b * x (c w) = d at p q
  have := rank_mul_le_left ((1 - x a * y) * d) v'
  rw [mul_assoc, ← q, ← mul_assoc, r, rank_one_sub_mul (y := v * y) i (by rw [← mul_assoc, ← p]), rank_mul_quasi e] at this
  grind

theorem rank_add_le (x : RankType B) (a b : B) : x.rank (a + b) ≤ x.rank a + x.rank b := by
  obtain ⟨E, _, x, rfl⟩ := x.exists_eq_type; simpa using norm_add_le ..

theorem exists_rank_nsmul {c : k →ᵣ B} (s : c.Serves) {I : RIdeal B} (h : ∀ r, ∀ a ∈ I, r * a ∈ I) {b} (m : b ∈ I) (n : ℕ) :
    ∃ a ∈ I, ∀ x : RankType B, x.rank a = min 1 (n * x.rank b) := by
  induction n with
  | zero => exact ⟨0, zero_mem _, fun x => by obtain ⟨E, _, x, rfl⟩ := x.exists_eq_type; simp⟩
  | succ n i =>
    obtain ⟨a, o, e⟩ := i
    obtain ⟨u, w, l⟩ := exists_rank_add s a b
    refine ⟨_, add_mem o (I.mul_mem (h u b m) w), fun x => ?_⟩
    have : x.rank (u * b * w) ≤ x.rank b := by obtain ⟨E, _, x, rfl⟩ := x.exists_eq_type; simpa using rank_mul_le_mid ..
    have := l x; have := e x; have := rank_add_le x a (u * b * w); have := x.rank_le_one (a + u * b * w); have := x.rank_nonneg b
    push_cast; grind

theorem exists_rank_one {c : k →ᵣ B} (s : c.Serves) {I : RIdeal B} (h : ∀ r, ∀ a ∈ I, r * a ∈ I) {K : Set (RankType B)} (o : IsCompact K)
    (n : ∀ x ∈ K, ∃ a ∈ I, 0 < x.rank a) : ∃ a ∈ I, ∀ x ∈ K, x.rank a = 1 := by
  refine o.induction_on (p := fun K => ∃ a ∈ I, ∀ x ∈ K, x.rank a = 1) ⟨0, by simp⟩ (fun _ _ l ⟨a, m, e⟩ => ⟨a, m, fun x k => e x (l k)⟩) ?_ fun x m => ?_
  · rintro _ _ ⟨a, m, e⟩ ⟨b, m', e'⟩
    obtain ⟨u, w, l⟩ := exists_rank_add s a b
    refine ⟨_, add_mem m (I.mul_mem (h u b m') w), fun x k => (x.rank_le_one _).antisymm (le_trans ?_ (l x))⟩
    obtain k | k := k
    exacts [by simp [e x k], by simp [e' x k]]
  obtain ⟨b, m, p⟩ := n x m
  obtain ⟨n, l⟩ := exists_lt_nsmul p 1
  obtain ⟨a, m, e⟩ := exists_rank_nsmul s h m n
  exact ⟨{x | 1 < n * x.rank b}, nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using l)), a, m,
    fun x k => (e x).trans (min_eq_left_of_lt k)⟩

theorem continuous_type_action : Continuous fun p : Z × RankType (Entire L) => α.tp p.1 p.2 := RankType.continuous_comap₂ fun a => α.continuous a

theorem isClosed_periodic (h : IsCompact C) : IsClosed (α.periodic C) := by
  have c (a : Entire L) : Continuous fun p : Z × RankType (Entire L) => p.2.rank (α.ent p.1 a - a) := continuous_iff_continuousAt.2 fun p =>
    ((RankType.continuous_rank (α.ent p.1 a - a)).snd'.tendsto p).congr_dist <| squeeze_zero (by simp) (fun q => q.2.abs_rank_sub_le ..) <| by
      simpa using (((α.continuous a).fst'.tendsto p).const_sub (α p.1 a)).norm
  convert (((h.prod isCompact_univ).inter_right (isClosed_iInter fun a => isClosed_eq (c a) (continuous_const (y := 0)))).image continuous_snd).isClosed
  ext; simp [Translations.periodic]

theorem exists_isClasses (h : IsCompact C) (o : 1 ∉ C) : ∃ C', C ⊆ C' ∧ IsClasses C' := by
  have c := h.image (f := (dist · 1)) (by fun_prop)
  refine ⟨(dist · 1) ⁻¹' ((dist · 1) '' C), subset_preimage_image .., ?_, by simpa, fun σ θ m => ?_⟩
  · obtain ⟨r, b⟩ := c.bddAbove
    exact (isCompact_closedBall 1 r).of_isClosed_subset (c.isClosed.preimage (by fun_prop)) fun _ m => b m
  · rwa [mem_preimage, ← dist_mul_right _ _ σ, ← dist_mul_left σ⁻¹, inv_mul_cancel_right, inv_mul_cancel_left, one_mul, inv_mul_cancel]

theorem IsClasses.type_action_mem_periodic (h : IsClasses C) {z} (m : z ∈ α.periodic C) (σ : Z) : α.tp σ z ∈ α.periodic C :=
  let ⟨θ, m, e⟩ := m; ⟨_, h.conj σ m, fun a => by simpa [← α.ent_mul] using e (α.ent σ a)⟩

theorem eq_one_of_ent (h : ∀ a, α.ent σ a = a) : σ = 1 := α.faithful σ fun a => by
  obtain ⟨q, m, r, o, e⟩ := resolves_entire L a
  have := congrArg (α σ) e
  rw [map_mul, map_one, map_sub, α.const σ m, show α σ r = r from congrArg CSubring.Ty.val (h (.mk r o))] at this
  simpa using (IsUnit.of_mul_eq_one_right _ e).mul_right_cancel (this.trans e.symm)

theorem exists_singular (α : Translations L Z) (h : IsCompact C) (o : 1 ∉ C) {ε : ℝ} (p : 0 < ε) :
    ∃ a : Entire L, IsUnit (a : L) ∧ ∀ z ∈ α.periodic C, z.rank a ≤ ε := by
  refine h.induction_on (p := fun C => ∃ a : Entire L, IsUnit (a : L) ∧ ∀ z ∈ α.periodic C, z.rank a ≤ ε) ⟨1, by simp [Translations.periodic]⟩
    (fun _ _ l ⟨a, u, e⟩ => ⟨a, u, fun z ⟨θ, m, k⟩ => e z ⟨θ, l m, k⟩⟩) ?_ fun θ m => ?_
  · rintro _ _ ⟨a, u, e⟩ ⟨b, w, f⟩
    refine ⟨a * b, u.mul w, fun z ⟨θ, m, k⟩ => ?_⟩
    obtain ⟨E, _, x, rfl⟩ := z.exists_eq_type
    rw [RankType.rank_type_hom, map_mul]
    exact m.elim (fun m => (rank_mul_le_left ..).trans (e _ ⟨θ, m, k⟩)) fun m => (rank_mul_le_right ..).trans (f _ ⟨θ, m, k⟩)
  obtain ⟨b, d⟩ := not_forall.1 (mt (eq_one_of_ent (α := α)) (ne_of_mem_of_not_mem m o))
  obtain ⟨n, l⟩ := exists_lt_nsmul (norm_sub_pos_iff.2 (mt CSubring.Ty.ext d)) 1
  obtain ⟨a, -, e⟩ := exists_rank_nsmul (entire L).serves (I := ⊤) (by simp) (b := α.ent θ b - b) trivial n
  refine ⟨{σ | n * ‖α θ b - α σ b‖ < ε}, nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)), a,
    isUnit_iff_rank.2 ((e (entire L).incl.tp).trans (min_eq_left_of_lt (by simpa using l))), fun z ⟨σ, m, k⟩ => ?_⟩
  have := z.abs_rank_sub_le (α.ent θ b - b) (α.ent σ b - b)
  rw [k, sub_zero] at this
  grw [e, min_le_right, le_of_abs_le this]; simpa using m.le

@[simp] theorem Var.pair_self : (Two.x L).pair (Two.y L) = .id _ := by ext <;> simp

namespace Ideals
variable (Γ : Ideals α) (x y : Var c) {f g : Two L}

@[simp] theorem of_self (P) : Γ.of P (Two.x L) (Two.y L) = Γ.I P := by
  rw [of, Var.pair_self]; exact le_antisymm ((RIdeal.push_le _).2 fun _ => id) fun _ => RIdeal.mem_push (NHom.id (Two L))

theorem push_of {c' : Const L →ᵣ B'} (φ : B →ᵣ B') (x' y' : Var c') (l : ∀ a, φ (x a) = x' a := by simp) (r : ∀ a, φ (y a) = y' a := by simp) :
    RIdeal.push φ (Γ.of P x y) = Γ.of P x' y' := RIdeal.push_push _ _ _ fun f => Var.map_pair φ x' y' f l r

theorem of_adj : Γ.of P.adj x y = Γ.of P y x := by
  have h (P : Profile Z) (x y : Var c) : Γ.of P y x ≤ Γ.of P.adj x y := (RIdeal.push_le _).2 fun f m =>
    Var.map_pair (x := Two.y L) (y := Two.x L) (x.pair y) y x f ▸ RIdeal.mem_push _ (Γ.adj_mem m)
  exact le_antisymm (by simpa using h P.adj y x) (h ..)

theorem of_shift : Γ.of (P.shift τ) x y = Γ.of P x (α.move τ y) := by
  have h (P : Profile Z) (τ) (y : Var c) : Γ.of P x (α.move τ y) ≤ Γ.of (P.shift τ) x y := (RIdeal.push_le _).2 fun f m =>
    Var.map_pair (x := Two.x L) (y := α.move τ (Two.y L)) (x.pair y) x (α.move τ y) f ▸ RIdeal.mem_push _ (Γ.shift_mem τ m)
  exact le_antisymm (by simpa using h (P.shift τ) τ⁻¹ (α.move τ y)) (h ..)

theorem of_sharp : Γ.of (P.sharp τ) x y = Γ.of P (α.move τ x) y := by rw [← of_adj, Profile.adj_sharp, of_shift, of_adj]

theorem exists_generators (P) (z : γ) : ∃ s : ℕ → Two L, s ⫫ z ∧ (∀ n, s n ∈ Γ.I P) ∧ Γ.I P ≤ hull (Two.base L) (⨆ n, img (s n)) := by
  obtain ⟨s, m, l⟩ := Γ.countable P
  obtain ⟨g, a⟩ := exists_apart_copy s z
  refine ⟨g • s, a, fun n => Γ.smul_mem g (m n), fun f k => smul_inv_smul g f ▸ smul_mem_hull (l (Γ.smul_mem g⁻¹ k)) g fun a h => le_hull ?_⟩
  simpa only [RIdeal.copy_iSup, RIdeal.copy_img, Pi.smul_apply] using (RIdeal.smul_mem_copy (g := g)).2 h

theorem eq_zero (h : 0 < P σ) (m : f ∈ Γ.I P) : (α.move σ y).pair y f = 0 := by
  have : Γ.of (P.sharp σ) y y ≤ ⊥ := (RIdeal.push_le _).2 fun f m => by
    rw [← Var.map_pair (x := .id L) (y := .id L) y.hom y y, Γ.diagonal (by simpa) m]; simp
  rw [of_sharp, of, RIdeal.push_le] at this
  simpa using this f m

theorem mul_mem_add (h : Q ⋐ P) (m : f ∈ Γ.I P) (n : g ∈ Γ.I A) (d : f ⫫ g) : f * g ∈ hull (Two.base L) (Γ.I (A + Q)) := by
  obtain ⟨β, p, k⟩ := ((Profile.frequently_thin_pos 1).and_eventually h.thin_left).exists
  have := Γ.binomial k m n d (Two.x L) (Two.x L) (Two.y L)
  simpa using hull_mono (sup_le ((RIdeal.push_le _).2 fun f m => by have := Γ.eq_zero (Two.x L) p m; simp_all) (Γ.of_self _).le) this

theorem exists_ne_zero {c : Const L →ᵣ E} {x y : Var c} (h : ∀ σ ∈ tsupport P, x ≠ α.move σ y) : ∃ f ∈ Γ.I P, x.pair y f ≠ 0 := by
  have iff (P) (y : Var c) : Γ.of P x y ≠ ⊥ ↔ ∃ f ∈ Γ.I P, x.pair y f ≠ 0 := by simp [-le_bot_iff, eq_bot_iff, of, RIdeal.push_le]
  refine P.thin_induction (p := fun P => ∃ f ∈ Γ.I P, x.pair y f ≠ 0) ⟨1, by simp [Γ.zero]⟩ fun σ m => ?_
  obtain ⟨a, n⟩ := not_forall.1 (mt Var.ext (h σ m))
  have p := norm_sub_pos_iff.2 n
  obtain ⟨Q, o, f, m, q, u, w, l, e⟩ := Γ.values a (half_pos p)
  obtain ⟨f, m, n⟩ := (iff (Q.shift σ) y).1 <| (Γ.of_shift x y).trans_ne <| (iff Q (α.move σ y)).2 ⟨f, m, fun z => by
    have := congrArg (‖x.pair (α.move σ y) ·‖) e
    simp only [map_sub, map_mul, z, Var.pair_x, Var.pair_y, Var.pair_base, sub_zero] at this
    have := this.trans_le (rank_mul_le_mid ..)
    rw [c.rank_map] at this; linarith⟩
  filter_upwards [Profile.thin_inside (P := Q.shift σ) (by simpa)] with β i A _ ⟨g, k, z⟩
  obtain ⟨t, d⟩ := exists_apart_copy f g
  refine ⟨_, Γ.closed _ (Γ.mul_mem_add i (Γ.smul_mem t m) k d), ?_⟩
  rw [map_mul, ← norm_ne_zero_iff, Apart.rank_mul ((x.pair y).apart ((x.pair y).apart d.symm).symm)]; simp [n, z]

end Ideals
end QuaternionForms.Global
