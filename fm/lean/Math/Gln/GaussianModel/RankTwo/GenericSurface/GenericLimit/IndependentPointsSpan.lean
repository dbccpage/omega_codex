import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Main
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.ImposedConditions
import Gln.GaussianModel.RankTwo.GenericSurface.Entropy.Main

noncomputable section
namespace RankTwoForms.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Finset Lin.Sub Entropy
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α ι κ : Type} [Fintype α] [Fintype ι] [Finite κ] {ω ε : ℝ}

theorem weighted_pack {Y : Rules W} {Φ : (α → Problem) → L.Sub κ} {Θ} (w : Y.Weighted ω Φ) (p : IsPacking Θ) (n : Neutral Θ) (i : ∀ P, Indep (Φ P) Θ) :
    Y.Weighted ω fun P => pack Θ (Φ P) where
  pos := w.pos
  bdl P := Bdl.pack n.1 (w.bdl P)
  rk_eq P Q := by rw [p.rk_pack (i P), p.rk_pack (i Q), w.rk_eq P Q]
  ht_le P := by
    have b := Bdl.comap (f := (.fst : Mat (κ ⊕ Unit) κ)) (w.bdl P)
    grw [pack, ht_map_le _ (Bdl.inf n.1 b), inf_comm, ht_inf_neutral b n, ht_comap_le _ (w.bdl P), w.ht_le]
  distAt_le P Q v := by
    have e X : pack Θ X = Θ.relImage (X ⊓ (packBase Θ).pow κ) := by rw [← p.packs.pack_inf_base, relImage, inf_comm _ Θ, pack]
    have m X : X ⊓ (packBase Θ).pow κ ∈ Set.Icc (Θ.comap .inl) (Θ.map .fst) :=
      ⟨fun x h => (p.packs.zero_iff (x := x) (y := 0) (by simpa using h)).2 rfl ▸ zero_mem _, inf_le_right.trans (by simp [← p.packs.unpack_top, unpack])⟩
    rw [e, e, distAt_relImage v n (m _) (m _), distAt_inf_pow v (i P).base (i Q).base]
    exact (mul_le_of_le_one_right (distAt_nonneg v ..) ((rk_mono le_top).trans (by simp))).trans (w.distAt_le P Q v)

def meet (Φ : (α → Problem) → L.Sub Unit) (P : ι × α → Problem) : ℝ := rk (univ.inf fun j => Φ fun a => P (j, a))

variable (Y : Coordinate W) (p : α → Equiv.Perm Site) (m : α → Member)

def Good (ξ : ℝ) (B : G) (s w : Leg) (e : Cls := 0) : Prop := ∀ a, Y.ex ((m a).problem (.on e B s w 0)) ≤ ξ

theorem eventually_good {n} (B : Fin n → G) (e : 0 < ε) : ∀ᶠ c in genericRows B, ∀ j, Good Y m ε (c.B j) c.s c.w :=
  (Y.eventually_within B (table m) e).mono fun c w => fun j a => by simpa [Rules.surplus, Entry.letter, Y.least_none] using! w (j, a)

theorem exists_flat : ∃ C, ∀ᶠ K : ℕ in atTop, ∀ {ω Φ}, Y.Weighted ω Φ → (∀ P, 1 - rk (Φ P) ≤ ω) → ∃ n ≤ K ^ C,
    Y.limit (meet Φ) (table (ι := Fin (n + 1)) m) - Y.limit (meet Φ) (table (ι := Fin (n + 2)) m) ≤ 2 * ω / K := by
  obtain ⟨C, h⟩ := Y.entropy
  obtain ⟨δ, d, lo⟩ := exists_pos_le fun z : α × Fin 2 => (m z.1).pos z.2
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
  refine ⟨C + 3, ?_⟩
  filter_upwards [big 2, big (Fintype.card α), eventually_all.2 fun a => (big (size (m a).g)).and (eventually_all.2 fun i => big ((m a).scale i / δ))]
    with K two card hi ω Φ w r
  have e a i : (Member.mk (m a).g fun i => (m a).leg i / .real δ).scale i = (m a).scale i / δ := by rw [Member.scale, Leg.coe_div, Leg.coe_real d]; rfl
  obtain ⟨ξ, o, h⟩ := h (κ := Unit) (fun a => ⟨(m a).g, fun i => (m a).leg i / .real δ⟩) (fun _ => K) K two card
    (fun _ => ⟨by linarith, Real.log_le_self (by simp)⟩) fun a => ⟨(hi a).1, fun i => e a i ▸ ⟨(one_le_div d).2 (lo (a, i)), (hi a).2 i⟩⟩
  let v n := Y.limit (meet Φ) (table (ι := Fin (n + 1)) m)
  have top : v 0 ≤ 1 := le_of_tendsto' (w.isTest_inf.tendsto 1 _) fun _ => (rk_mono le_top).trans (by simp)
  have le (n : ℕ) : 1 - v n ≤ ω * ((n + 1) / K + K * K * K ^ C) := by
    refine le_of_tendsto ((w.isTest_inf.tendsto 1 _).const_sub 1) ((eventually_good Y m 1 o).mono fun c g => ?_)
    have e (x y : Leg) : x / .real δ * (.real δ * y) = x * y := by rw [← mul_assoc, div_mul_cancel]
    simpa [Member.problem, e] using! h w (by simpa using r) c.B (s := .real δ * c.s) (w := .real δ * c.w) (by simpa only [Member.problem, e] using! g)
  obtain ⟨n, l, h⟩ := exists_le_of_sum_le (f := fun n => v n - v (n + 1)) (g := fun _ => 2 * ω / K) (nonempty_range_add_one (n := K ^ (C + 3))) <| by
    grw [sum_range_sub', top, le]
    exact le_of_eq (by simp; field)
  exact ⟨n, mem_range_succ_iff.1 l, h⟩

theorem exists_spanning (e : 0 < ε) : ∃ (n : ℕ) (ω t : _), Y.IsTest ω 0 t ∧ ∃ ξ > 0, ∀ (c : Rows (Fin n)) B e e', (∀ j, Good Y m ξ (c.B j) c.s c.w (e j)) →
    t (fun a => c.on e (table m a)) ≤ Y.limit t (table m) + ξ → Good Y m ξ B c.s c.w e' →
    Spans ε (fun j => blockOf (Y.member (.on (e j) (c.B j) c.s c.w 0)) p m) (blockOf (Y.member (.on e' B c.s c.w 0)) p m) := by
  obtain _ | _ := isEmpty_or_nonempty α
  · exact ⟨1, _, _, Y.isTest_zero, 1, one_pos, fun _ _ _ _ _ _ _ _ => ⟨0, (rk_mono le_top).trans (by simpa using add_nonneg (rk_nonneg _) e.le)⟩⟩
  have t := Set.countable_iUnion fun a => Y.countable.image (p a)
  have on (P : α → Problem) : On (⋃ a, p a '' Y.sites) (blockOf Y.val p P) :=
    Class.sigma _ fun a => On.mono (On.image (Y.on _) _) (Set.subset_iUnion (p · '' Y.sites) a)
  have : Nonempty (Σ _ : α, Unit) := ⟨Classical.arbitrary α, ()⟩
  obtain ⟨Θ, k, b, z, o⟩ := exists_fresh_packing L (Σ _ : α, Unit) t
  have i P := On.indep_compl (on P) o
  have r P : rk (pack Θ (blockOf Y.val p P)) = 1 / 2 := by rw [k.rk_pack (i P)]; simp [rk_sigma, Y.rk_val]
  obtain ⟨T, c, on'⟩ : ∃ T : Set Site, T.Countable ∧ ∀ P, On T (pack Θ (blockOf Y.val p P)) :=
    let ⟨_, c, o⟩ := exists_on Θ
    ⟨_, c.union t, fun P => Class.pack _ (On.mono o Set.subset_union_left) (On.mono (on P) Set.subset_union_right)⟩
  obtain ⟨g, copies, -⟩ := exists_copies ℕ Set.countable_empty c c (by simp)
  obtain ⟨δ, d, eq⟩ : ∃ δ > 0, ε / Nat.card (Σ _ : α, Unit) = 2 * δ := ⟨_, half_pos (div_pos e (Nat.cast_pos.2 Nat.card_pos)), (mul_div_cancel₀ _ two_ne_zero).symm⟩
  obtain ⟨C, flat⟩ := exists_flat Y m
  have lim C := tendsto_pow_const_mul_const_pow_of_lt_one C (Real.exp_nonneg (-2 * δ ^ 2)) (by simp; positivity)
  obtain ⟨N, flat, few, one⟩ := (((tendsto_id.const_mul_atTop' (r := 64) (by simp)).eventually flat).and
    (((((lim C).const_mul (64 ^ C)).add ((lim 0).const_mul 2)).eventually_lt_const (u := 1 / 2) (by simp)).and (eventually_ge_atTop 1))).exists
  obtain ⟨w, corank⟩ := Rules.Weighted.finsetSup (Y := Y.toRules) (q := 1 / 2) (ω := 2) (Φ := fun n P => perm (g n) (pack Θ (blockOf Y.val p P)))
    (fun n => by rw [one_div_mul_cancel two_ne_zero]; exact (weighted_pack (Y.weighted_block p) k ⟨b, z⟩ i).copy (g n))
    (fun n P => by rw [(perm _).rk_eq, r]; norm_num) (fun n P => On.image (on' P) _) copies.pairwise one_half_pos two_pos (range N)
  rw [card_range] at w corank
  set Φ := fun P => (range N).sup fun n => perm (g n) (pack Θ (blockOf Y.val p P))
  have q : 0 < (1 / 2 : ℝ) ^ N := by positivity
  replace one : (1 : ℝ) ≤ N := mod_cast one
  obtain ⟨n, l, flat⟩ := flat w fun P => by rw [corank]; nlinarith
  obtain ⟨ξ, pos, next, small⟩ := ((Y.limit_le_on (Fin (n + 2) × α) (n + 2) (div_pos (div_pos q four_pos) w.pos)).and
    (eventually_le_nhds (b := (1 / 2) ^ N / 8) (by positivity))).exists_gt
  refine ⟨n + 1, _, meet Φ, w.isTest_inf, ξ, pos, fun R B u v good test new => .of_pack k o t (fun _ => on _) (on _) (eq ▸ ?_)⟩
  refine spans_of_rankModulo_powerKernel_le (N := N) copies c (fun _ => on' _) (on' _) (fun _ => (r _).trans (r _).symm) ((r _).trans_lt (by norm_num)) d.le (few.trans_le' ?_) ?_
  · grw [Fintype.card_fin, l, mul_comm _ (N : ℝ), Real.exp_nat_mul]
    exact le_of_eq (by push_cast [id]; ring)
  replace next := @next (table m) ⟨Fin.cons B R.B, R.s, R.w⟩ (Fin.cons v u) _ (meet Φ) (fun ⟨j, a⟩ => (sub_le_self _ (Y.zero_le_least _)).trans <| by
    cases j using Fin.cases; exacts [new a, good _ a]) w.isTest_inf
  replace flat := flat.trans (c := (1 / 2) ^ N / 8) (by push_cast [id]; rw [div_le_iff₀ (by positivity)]; nlinarith)
  rw [mul_div_cancel₀ _ w.pos.ne', meet, Fin.univ_succ, inf_cons, inf_map, inf_comm] at next
  rw [excess_eq_rank_sub_rank_inf₂, show rk (pack Θ (blockOf (Y.member _) p m)) = _ from r _]
  exact (sub_le_sub test (sub_le_iff_le_add.2 next)).trans (by norm_num; linarith)

end RankTwoForms.Limit
