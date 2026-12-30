import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.AmbientStages

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open Grand GaussianFoundations.Laurent QuaternionForms Filter Topology Diagonal
open GaussianFoundations GaussianFoundations.Galois
open Grand.Variety (late Consts Serves)
open scoped ENNReal Pointwise

theorem exists_unit_near {R : Type} [CField R] (a : R) : ∃ c c' : Const R, ‖(c' : R)‖ ≤ 1 - ‖a‖ ∧ IsUnit (a * c + c') := by
  obtain ⟨e, q, i, r, ⟨y, rfl⟩, k, -⟩ := Special.Place.exists_complement a
  obtain ⟨c, h⟩ := exists_entire_row ![a, 1 - e]
  refine ⟨c 0, (1 - e) * c 1, by grw [Const.rank_coe, rank_mul_le_left, rank_one_sub i, r], ?_⟩
  obtain ⟨⟨x, -, p⟩, x', -, p'⟩ := Fin.forall_fin_two.1 h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at p p'
  refine .of_mul_eq_one (x * y + x' * (1 - a * y)) ?_
  push_cast
  linear_combination (norm := noncomm_ring) k - p * y - p' * (1 - a * y)

variable {L : GaussianFoundations.Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {D D' : ℝ × ℝ} {t ε : ℝ} {s c : S.R}

@[simp] theorem smul_theta (g : 𝔖) (D) : g • S.theta D = S.theta D := by simp only [Square.theta, smul_mul', ← map_smul, S.Θ_scalar]

theorem commute_theta (D) (s : S.R) : Commute (S.theta D) s := (Apart.of_fixed (smul_theta · D)).commute

@[simp] theorem theta_zero : S.theta 0 = 1 := by simp [Square.theta]

theorem theta_add (D D') : S.theta (D + D') = S.theta D * S.theta D' := by
  simp only [Square.theta, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul, map_mul]
  exact Commute.mul_mul_mul_comm (Apart.of_fixed fun g => by rw [← map_smul, S.Θ_scalar]).commute _ _

@[simp] theorem theta_mul (D D') (s : S.R) : S.theta D * (S.theta D' * s) = S.theta (D + D') * s := by rw [theta_add, mul_assoc]

theorem isUnit_theta (D) : IsUnit (S.theta D) := .of_mul_eq_one (S.theta (-D)) (by simp [← theta_add])

theorem theta_mem (p : 0 ≤ D) : S.theta D ∈ S.sec D := by simpa [Square.theta] using S.mul_mem (S.Θ_mem p.1).1 (S.Θ_mem p.2).2

variable (S) in
abbrev act : S.R →+* Module.End S.Λ S.Amb := Module.toModuleEnd S.Λ S.Amb

theorem im_eq (s : S.R) (D) : S.im s D = (S.Γ D).map (act S s) := rfl

theorem map_act (s c : S.R) (X : Submodule S.Λ S.Amb) : (X.map (act S c)).map (act S s) = X.map (act S (s * c)) := by
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

theorem im_le (m : s ∈ S.sec D) : S.im s D' ≤ S.Γ (D + D') := Submodule.map_le_iff_le_comap.2 fun _ => S.smul_mem m

theorem len_unit (u : IsUnit s) (X : Submodule S.Λ S.Amb) : S.G (X.map (act S s)) ⊥ = S.G X ⊥ := by
  simpa using S.G.map_eq ((Module.End.isUnit_iff _).1 (u.map (act S))).1 X ⊥

variable {K : Type} [OpField K] [Consts K S.F] (h : Facts S 𝓖 K)

namespace Facts

@[reducible] def field : CField S.R := haveI := h.serves; withConsts (UltraPower K late) S.R

theorem mem_consts : s ∈ h.field.const ↔ ∃ c : ℕ → K, UltraPower.mk late (Place.coeff S.F c) = s :=
  (UltraPower.mk_surjective late).exists.trans (exists_congr fun c => (Variety.emb_mk c).congr_left)

theorem const_sec (m : c ∈ h.field.const) : c ∈ S.sec 0 := let ⟨x, e⟩ := h.mem_consts.1 m; e ▸ h.const_mem x

include h

theorem le_len (p : S.R) (D) : .ofReal ‖p‖ * S.G (S.Γ D) ⊥ ≤ S.G (S.im p D) ⊥ := by
  let _ := h.field
  obtain ⟨e, γ, δ, i, -, r, q⟩ := Special.Place.exists_block (CField.serves S.R) (.id _) p
  have stable (c : Const S.R) (ξ) (m : ξ ∈ S.Γ D) : (c : S.R) • ξ ∈ S.Γ D := by simpa using S.smul_mem (h.const_sec c.mem) m
  obtain ⟨y, k⟩ := mul_dvd_of_rank (a := (e : S.R)) (b := γ * p * δ * e) (by simp only [← mul_assoc]; exact (r.trans q.symm).le)
  replace i : (e : S.R) * e = e := congrArg Const.val i
  have u : IsUnit (e * γ * p * δ * e + (1 - e) : S.R) := .of_mul_eq_one (e * y + (1 - e)) (by
    linear_combination (norm := noncomm_ring) (e * γ * p * δ - 1) * i * (y - 1) - k)
  calc _ = S.G ((S.Γ D).map (act S e)) ⊥ := (congrArg (ENNReal.ofReal · * _) r.symm).trans (len_map S.G ((act S).comp (Const.incl S.R).toRingHom) stable (S.finite D) e).symm
    _ = S.G ((((S.Γ D).map (act S (δ * e : Const S.R))).map (act S p)).map (act S (e * γ))) (.map (act S (e * γ)) ⊥) := by
      rw [← len_unit u, map_act, map_act, map_act, Submodule.map_bot, Const.coe_mul]
      congr 3; linear_combination (norm := noncomm_ring) (e * γ * p * δ - 1) * i
    _ ≤ _ := (S.G.map_le ..).trans (S.G.mono_left (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (stable _))))

theorem exists_fraction {A : Set S.R} (p : 0 < t) (l : S.G (S.im c (t, t)) (⨆ f ∈ A, S.im f (t, t)) < .ofReal ε * S.G (S.Γ (t, t)) ⊥) :
    ∃ σ ∈ S.sec (t, t), IsUnit σ ∧ ∃ β ∈ AddSubmonoid.closure (A * (S.sec (t, t) : Set S.R)), ‖c * σ - β‖ ≤ ε := by
  let _ := h.field
  obtain ⟨J, mem⟩ : ∃ J : AddSubmonoid S.R, ∀ {σ}, σ ∈ J ↔ σ ∈ S.sec (t, t) ∧ c * σ ∈ AddSubmonoid.closure (A * (S.sec (t, t) : Set S.R)) :=
    ⟨(S.sec (t, t)).toAddSubmonoid ⊓ (AddSubmonoid.closure (A * (S.sec (t, t) : Set S.R))).comap (AddMonoidHom.mulLeft c), .rfl⟩
  have sec {σ} (m : σ ∈ S.sec (t, t)) (γ : Const S.R) : σ * γ ∈ S.sec (t, t) := by simpa using S.mul_mem m (h.const_sec γ.mem)
  have right {σ} (m : σ ∈ J) (γ : Const S.R) : σ * γ ∈ J := mem.2 ⟨sec (mem.1 m).1 γ, mul_assoc c σ γ ▸
    (AddSubmonoid.closure_le (S := (AddSubmonoid.closure (A * (S.sec (t, t) : Set S.R))).comap (AddMonoidHom.mulRight (γ : S.R)))).2
      (Set.mul_subset_iff.2 fun f a b m => AddSubmonoid.subset_closure ⟨f, a, _, sec m γ, (mul_assoc ..).symm⟩) (mem.1 m).2⟩
  have row {ι : Type} [Fintype ι] {σ : ι → S.R} (m : ∀ i, σ i ∈ J) : ∃ τ ∈ J, ∀ i, τ ∣ σ i :=
    let ⟨γ, k⟩ := exists_entire_row σ; ⟨_, sum_mem fun i _ => right (m i) (γ i), fun i => (k i).imp fun _ => And.right⟩
  by_contra! no
  have small {σ} (m : σ ∈ J) : ‖σ‖ ≤ 1 - ε := by
    obtain ⟨γ, γ', r, u⟩ := exists_unit_near (S.theta (-(t, t)) * σ)
    have k := no _ (add_mem (mem.1 (right m γ)).1 (sec (theta_mem ⟨p.le, p.le⟩) γ')) (by
      simpa only [mul_add, mul_assoc, theta_mul, add_neg_cancel, theta_zero, one_mul] using (isUnit_theta (t, t)).mul u) _ (mem.1 (right m γ)).2
    grw [mul_add, add_sub_cancel_left, rank_mul_le_right, rank_mul_le_right, r, rank_unit_mul (isUnit_theta _)] at k
    linarith
  have dvd {x} (m : x ∈ Submodule.span S.Rᵐᵒᵖ (J : Set S.R)) : ∃ τ ∈ J, τ ∣ x := by
    obtain ⟨_, a, σ, rfl⟩ := Submodule.mem_span_set'.1 m
    exact (row (σ · |>.2)).imp fun _ k => ⟨k.1, Finset.dvd_sum fun i _ => (k.2 i).mul_right _⟩
  obtain ⟨q, i, e⟩ := saturated_iff_img.1 (Rk.closed_closure (Submodule.span S.Rᵐᵒᵖ (J : Set S.R)))
  have rank : Rk (img q) ⊥ ≤ .ofReal (1 - ε) := by
    rw [← e, Rk.closure_left]
    refine Rk.le_of_fg fun _ l ⟨T, e⟩ => ?_
    choose σ m d using fun x : T => dvd (l (e ▸ Submodule.subset_span x.2))
    obtain ⟨τ, m, k⟩ := row m
    exact (Rk.mono_left (e ▸ Submodule.span_le.2 fun x m => mem_img.2 ((k ⟨x, m⟩).trans (d _)))).trans ((Rk_img τ).trans_le (ENNReal.ofReal_le_ofReal (small m)))
  replace rank : ‖q‖ ≤ 1 - ε := (ENNReal.ofReal_le_ofReal_iff (by simpa using small (zero_mem J))).1 ((Rk_img q).ge.trans rank)
  refine l.not_ge (le_trans (by rw [rank_one_sub i]; gcongr; linarith) ((h.le_len (1 - q) (t, t)).trans ?_))
  rw [Square.im, Square.im, S.G.map_left, S.G.map_left, ← S.G.self_inf _ (.comap _ (⨆ _, _))]
  refine S.G.anti_right fun ξ ⟨m, k⟩ => by_contra fun z => ?_
  obtain ⟨T, k⟩ := Submodule.mem_iSup_iff_exists_finset.1 (show c • ξ ∈ ⨆ f : A, S.im f (t, t) by rwa [iSup_subtype' (p := (· ∈ A))] at k)
  obtain ⟨x, k⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 k
  choose η n x' using fun f : T => show ∃ η ∈ S.Γ (t, t), f.1.1 • η = x f from (x f).2
  obtain ⟨b, m, k, z⟩ := h.kernel (ι := Option T) (g := (·.elim (-c) (·.1))) (p := (·.elim (1 - q) 0)) (ξ := (·.elim ξ η)) p (Option.forall.2 ⟨m, n⟩)
    (by simp only [Fintype.sum_option, Option.elim, x', Finset.sum_coe_sort T (x · |>.1), k, neg_smul, neg_add_cancel]) (by simpa using z)
  simp only [Fintype.sum_option, Option.elim, neg_mul, neg_add_eq_zero] at k z
  obtain ⟨y, k⟩ := mem_img.1 (e ▸ Rk.le_closure _ (Submodule.subset_span (mem.2 ⟨m none, k ▸ sum_mem fun f _ => AddSubmonoid.subset_closure (Set.mul_mem_mul f.1.2 (m _))⟩)))
  simp [k, ← mul_assoc, sub_mul, i] at z

theorem exists_ore {a : ℝ} (o : 0 ≤ a) (m : c ∈ S.sec (a, a)) (k : s ∈ S.sec (a, a)) (u : IsUnit s) (p : 0 < ε) :
    ∃ t ≥ 0, ∃ β ∈ S.sec (t, t), ∃ σ ∈ S.sec (t, t), IsUnit σ ∧ ‖c * σ - s * β‖ ≤ ε := by
  have lim := (tendsto_id.const_div_atTop a).add_const 1
  obtain ⟨t, t0, large⟩ := ((eventually_gt_atTop 0).and (((lim.mul lim).pow S.d).eventually_lt_const (u := 1 + ε) (by simpa))).exists
  obtain ⟨σ, n, i, β, b, l⟩ := h.exists_fraction (A := {s}) (c := c) (ε := ε) t0 <| by
    have e := S.G.add_of_le (im_le (D' := (t, t)) k) bot_le
    have := S.vol_pos
    rw [im_eq, len_unit u] at e
    grw [iSup_singleton, im_le m, im_eq, ENNReal.eq_sub_of_add_eq (S.finite _) e, Prod.mk_add_mk, S.len_eq t0 t0, S.len_eq (by positivity) (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul p.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [id, div_add_one t0.ne', div_mul_div_comm, div_pow, div_lt_iff₀ (by positivity)] at large
    nlinarith
  obtain ⟨β, b', rfl⟩ := AddSubmonoid.closure_le (S := (S.sec (t, t)).toAddSubmonoid.map (AddMonoidHom.mulLeft s)) |>.2 (by simp) b
  exact ⟨t, t0.le, β, b', σ, n, i, l⟩

theorem exists_functions : letI := h.field; ∃ R : ConstSubfield S.R, ∀ a, a ∈ R ↔ IsFunction S a := by
  let _ := h.field
  have raise {s : S.R} {t} (m : S.theta (t, t) * s ∈ S.sec (t, t)) : ∀ᶠ r in atTop, S.theta (r, r) * s ∈ S.sec (r, r) := (eventually_ge_atTop t).mono fun r l => by
    simpa using S.mul_mem (theta_mem (D := (r - t, r - t)) ⟨sub_nonneg.2 l, sub_nonneg.2 l⟩) m
  let B : CSubring S.R := {
    carrier := {s | ∀ᶠ r in atTop, S.theta (r, r) * s ∈ S.sec (r, r)}
    zero_mem' := by simp
    one_mem' := raise (t := 0) (by simpa [Prod.mk_zero_zero] using S.one_mem)
    const_le _ m := raise (t := 0) (by simpa [Prod.mk_zero_zero] using h.const_sec m)
    neg_mem' := by simp
    add_mem' a b := (Eventually.and a b).mono fun _ m => by rw [mul_add]; exact add_mem m.1 m.2
    mul_mem' {x y} a b := let ⟨t, m⟩ := (Eventually.and a b).exists; raise (t := t + t) (by
      simpa [← (commute_theta _ x).left_comm, mul_assoc] using S.mul_mem m.1 m.2)
    smul_mem' g _ a := Eventually.mono a fun _ m => by simpa using S.copy_mem g m }
  have out {s t} (m : s ∈ S.sec (t, t)) : S.theta (-(t, t)) * s ∈ B := raise (t := t) (by simpa [Prod.mk_zero_zero])
  have pair {x y} (a : x ∈ B) (b : y ∈ B) := ((eventually_ge_atTop 0).and (Eventually.and a b)).exists
  have scale (D) (x y σ β : S.R) : ‖x * (S.theta D * σ) - y * (S.theta D * β)‖ = ‖x * σ - y * β‖ := by
    rw [← (commute_theta D x).left_comm, ← (commute_theta D y).left_comm, ← mul_sub, rank_unit_mul (isUnit_theta D)]
  let Near (x : S.R) := ∀ ε > 0, ∃ β ∈ B, ∃ σ ∈ B, IsUnit σ ∧ ‖x * σ - β‖ ≤ ε
  have mem {x} (m : x ∈ B) : Near x := fun ε p => ⟨x, m, 1, one_mem B, isUnit_one, by simp [p.le]⟩
  have key {x s} (k : Near x) (m : s ∈ B) : Near (x * s) := fun ε p => by
    obtain ⟨β, b, σ, n, u, l⟩ := k _ (half_pos p)
    obtain ⟨a, o, m, n⟩ := pair m n
    obtain ⟨t, -, β', b', σ', n', u', l'⟩ := h.exists_ore o m n ((isUnit_theta _).mul u) (half_pos p)
    refine ⟨_, mul_mem b (out b'), _, out n', (isUnit_theta _).mul u', ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_sub, rank_unit_mul (isUnit_theta _)] at l'
    grw [scale, show x * s * σ' - β * β' = x * (s * σ' - σ * β') + (x * σ - β) * β' by noncomm_ring, norm_add_le, rank_mul_le_right, rank_mul_le_left, l, l', add_halves]
  refine ⟨{
    carrier := {x | Near x}
    zero_mem' := mem (zero_mem B)
    one_mem' := mem (one_mem B)
    const_le _ m := mem (B.const_mem m)
    neg_mem' k := by simpa using key k (neg_mem (one_mem B))
    add_mem' {x y} a b ε p := ?_
    mul_mem' {x y} a b ε p := ?_
    smul_mem' g x h ε p := let ⟨β, m, σ, n, u, l⟩ := h ε p; ⟨_, B.smul_mem g m, _, B.smul_mem g n, isUnit_copy_iff.2 u, by rwa [← smul_mul', ← smul_sub, rank_smul]⟩
    isClosed' := isClosed_of_closure_subset fun x a ε p => ?_
    inverse_mem' {x} a ε p := ?_ }, fun x => forall₂_congr fun ε _ => ⟨fun ⟨β, m, σ, n, u, l⟩ => ?_, fun ⟨t, _, β, m, σ, n, u, l⟩ => ?_⟩⟩
  · obtain ⟨β, m, σ, n, u, l⟩ := b _ (half_pos p)
    obtain ⟨β', m', σ', n', u', l'⟩ := key a m _ (half_pos p)
    refine ⟨_, m', _, mul_mem n n', u.mul u', ?_⟩
    grw [show x * y * (σ * σ') - β' = x * (y * σ - β) * σ' + (x * β * σ' - β') by noncomm_ring, norm_add_le, rank_mul_le_mid, l, l', add_halves]
  · obtain ⟨β, m, σ, n, u, l⟩ := b _ (half_pos p)
    obtain ⟨β', m', σ', n', u', l'⟩ := key a n _ (half_pos p)
    refine ⟨_, add_mem m' (mul_mem m n'), _, mul_mem n n', u.mul u', ?_⟩
    grw [show (x + y) * (σ * σ') - (β' + β * σ') = (y * σ - β) * σ' + (x * σ * σ' - β') by noncomm_ring, norm_add_le, rank_mul_le_left, l, l', add_halves]
  · obtain ⟨y, a, k⟩ := Metric.mem_closure_iff.1 a _ (half_pos p)
    obtain ⟨β, m, σ, n, u, l⟩ := a _ (half_pos p)
    exact ⟨β, m, σ, n, u, by grw [norm_sub_le_norm_sub_add_norm_sub _ (y * σ), l, ← sub_mul, rank_mul_le_left, ← dist_eq_norm, k, add_halves]⟩
  · by_cases i : IsUnit x
    swap; · exact Ring.inverse_non_unit x i ▸ mem (zero_mem B) ε p
    obtain ⟨β, m, σ, n, u, l⟩ := a _ (half_pos p)
    obtain ⟨γ, γ', r, u'⟩ := exists_unit_near β
    refine ⟨_, mul_mem n (B.coe_const_mem γ), _, add_mem (mul_mem m (B.coe_const_mem γ)) (B.coe_const_mem γ'), u', ?_⟩
    grw [← rank_unit_mul i, mul_sub, Ring.mul_inverse_cancel_left _ _ i, show β * γ + γ' - x * (σ * γ) = γ' - (x * σ - β) * γ by noncomm_ring, norm_sub_le, r, rank_mul_le_left]
    linarith [isUnit_iff_rank.1 (i.mul u), norm_sub_norm_le (x * σ) β]
  · exact let ⟨t, o, m, n⟩ := pair m n; ⟨t, o, _, m, _, n, (isUnit_theta _).mul u, by simpa only [one_mul] using (scale _ x 1 σ β).trans_le (by simpa)⟩
  · exact ⟨_, out m, _, out n, (isUnit_theta _).mul u, by simpa only [one_mul] using (scale _ x 1 σ β).trans_le (by simpa)⟩

end Facts
end FormsAsCovers.Blur.Skoda
