import Gln.GaussianModel.FormsAsCovers.Sheaf.Growth.RayPowers
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Growth
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Main
import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.ApproximateGraph

namespace FormsAsCovers.Sheaf.Growth

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology FormsAsCovers.Sheaf.Ring
open Grand.Toric (seg)
open Submodule (span subset_span)
open UltraPower (diag)
open scoped Pointwise

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d a n q M : ℕ} {X : Variety K E d} {D h : Val E → ℝ} {χ : E} {θ : ℝ} {N V : Set X.F}

def Fits (X : Variety K E d) (D : Val E → ℝ) (χ : E) (a : ℕ) : Prop := ∃ ξ : X.Amb, ξ ≠ 0 ∧ ∀ j ≤ a, X.unit (j • χ) • ξ ∈ X.Γ D

theorem exists_fits (v : 0 < X.vol D) (χ : E) (M : ℕ) : ∃ a, Fits X D χ a ∧ (a < M → ¬Fits X D χ (a + 1)) := by
  by_contra! all
  obtain ⟨ξ, m, n⟩ := (X.Γ D).ne_bot_iff.1 fun e => by simp [Pads.vol, e] at v
  exact (all M (Nat.rec ⟨ξ, n, by simpa⟩ (fun a h => (all a h).2) M)).1.false

theorem Fits.neg : Fits X D χ a → Fits X D (-χ) a
  | ⟨ξ, n, m⟩ => ⟨X.unit (a • χ) • ξ, (X.unit.val_isUnit _).smul_eq_zero.not.2 n, fun j l => by
    simpa only [← mul_smul, ← AddChar.map_add_eq_mul, sub_nsmul _ l, smul_neg, add_comm] using m _ (a.sub_le j)⟩

theorem Fits.exists_section : Fits X D χ a → ∃ σ, IsUnit σ ∧ ∀ j ≤ a, X.unit (j • χ) * σ ∈ X.𝒜 D := by
  rintro ⟨ξ, ne, m⟩
  obtain ⟨b, mem, eq, unit⟩ := X.exists_isUnit (D := fun _ => D) (ξ := fun j : Fin (a + 1) => X.unit (j.1 • χ) • ξ) (p := fun j => if j = 0 then 1 else 0)
    (g := fun k j => (if j = k then 1 else 0) - if j = 0 then X.unit (k.1 • χ) else 0) (fun _ _ s => .sub_left (by split <;> simp) (by split <;> simp [X.commute_unit]))
    (fun _ _ => by split <;> simp) (fun j => m j j.is_le) (by simp [sub_smul]) (by simpa)
  simp [sub_mul, sub_eq_zero] at eq unit
  exact ⟨_, unit, fun j l => eq ⟨j, Nat.lt_succ_of_le l⟩ ▸ mem _⟩

theorem Fits.exists_unit (f : Fits X D χ a) {U} (u : U ∈ X.sections D) : ∃ σ, IsUnit σ ∧ (fun j : ℕ => X.x (j • χ) * σ) '' Iic a ∈ U := by
  obtain ⟨σ, unit, mem⟩ := f.exists_section
  obtain ⟨σ, rfl⟩ := UltraPower.mk_surjective late σ
  choose c small inv using fun n => exists_isUnit_add K (σ n)
  have z : UltraPower.mk late (fun n => emb K X.F (c n)) = 0 := norm_le_zero_iff.1 <| le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..)
    (by simpa [isUnit_iff_rank.1 unit] using (UltraPower.tendsto_rank late σ).const_sub 1) fun n => ((emb K X.F).rank_map _).trans_le (small n)
  obtain ⟨n, k⟩ := ((Pigeon.tendsto_terms (D := D) X.axioms ((finite_Iic a).image fun j => (fun _ => X.x (j • χ)) * (σ + fun n => emb K X.F (c n)))
    (forall_mem_image.2 fun j l => by rw [map_mul, map_add, z, add_zero]; exact mem j l)).eventually_mem u).exists
  exact ⟨_, inv n, by rwa [image_image] at k⟩

theorem exists_digits (p : IsPolytope D) {φ : E} (m : ∀ G : Val E, G φ ≤ D G + q * (a + 1) * seg χ G) :
    ∃ k ≤ q, ∃ j ≤ a, ∃ ψ, (∀ G : Val E, G ψ ≤ D G + seg χ G) ∧ k • (a + 1) • χ + j • χ + ψ = φ := by
  obtain ⟨j, l, near⟩ := exists_monomial (J := q * (a + 1)) (ψ := χ) (φ := φ) p fun G => (m G).trans (by simpa [add_mul] using Toric.seg_nonneg χ G)
  exact ⟨j / (a + 1), Nat.div_le_of_le_mul (by linarith), j % (a + 1), Nat.le_of_lt_succ (j.mod_lt a.succ_pos), _, near, by
    rw [← mul_smul, ← add_smul, Nat.div_add_mod', add_sub_cancel]⟩

theorem Fits.vol_le (f : Fits X (h + h) χ a) (p : IsPolytope h) (ab : Ring.Absorbs X h) (le : seg χ ≤ h) (q : ℕ) :
    X.vol (((q * (a + 1) : ℕ) : ℝ) • seg χ + (h + h)) ≤ (q + 1 : ℕ) * X.vol ((6 : ℕ) • h) := by
  obtain ⟨σ, unit, mem⟩ := f.exists_section
  obtain ⟨t, t0, low⟩ := ab
  obtain ⟨s, sub, cover⟩ := exists_units X ((Toric.isPolytope_seg χ).natCast_smul (q * (a + 1))) (p.add p) t0
  let Z (k : ℕ) := (X.Γ (6 • h)).map (X.act (X.unit (k • (a + 1) • χ)))
  have few (n : ℕ) : Rk ((Finset.range n).sup Z) ⊥ ≤ n * Rk (X.Γ (6 • h)) ⊥ := by
    induction n with
    | zero => simp
    | succ n ih => grw [Finset.range_add_one, Finset.sup_insert, Rk.sup_le_add, ih, Nat.cast_succ, add_one_mul, add_comm, gauge_map_le]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (vol_nonneg ..)), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← Rk_Γ, ← Rk_Γ,
    ← gauge_map_eq _ (injective_act X unit)]
  refine (Rk.mono_left (Submodule.map_le_iff_le_comap.2 (cover.trans (Finset.sup_le fun φ m => Submodule.map_le_iff_le_comap.2 fun ξ x => ?_)))).trans (few _)
  obtain ⟨k, l, j, l', ψ, near, rfl⟩ := exists_digits (q := q) (a := a) (χ := χ) (φ := φ) .zero fun G => by simpa using sub m G
  refine Finset.le_sup (f := Z) (Finset.mem_range_succ_iff.2 l) ⟨_, smul_mem_Γ (X.mul_mem (X.unit_mem near) (mem j l')) x fun G => ?_, ?_⟩
  · have : t * X.H G ≤ h G := low G
    simp; linarith [le G]
  · change X.unit _ • _ • ξ = σ • X.unit _ • ξ
    simp only [← mul_smul, ← (X.commute_unit _ σ).eq, ← mul_assoc, ← AddChar.map_add_eq_mul]; congr 3; abel

theorem eq_zero_of_value (p : IsPolytope D) (f : ¬Fits X D χ a) {u} (m : u ∈ polys n (X.Γ D)) (e : value (Values K)ᵐᵒᵖ _ (X.unit (a • χ)) u = 0) : u = 0 := by
  by_contra ne
  obtain ⟨k, z, min⟩ := u.support.exists_min_image id (by simpa)
  refine f (neg_neg χ ▸ Fits.neg ⟨u k, by simpa using z, fun j l => ?_⟩)
  have mem {c : ℝ} {φ ψ : E} i (eq : ∀ G : Val E, G φ = c * G ψ) (lo : 0 ≤ c) (hi : c ≤ (n + 1) * a) :
      X.unit φ • u i ∈ X.Γ fun G => D G + max (G (((n + 1) * a) • ψ)) 0 := smul_mem_Γ (X.unit_mem fun _ => le_rfl) (m.1 i) fun G => by
    rw [add_comm, add_le_add_iff_left, eq, map_nsmul, nsmul_eq_mul, le_max_iff]; push_cast
    exact (le_total 0 (G ψ)).imp (mul_le_mul_of_nonneg_right hi) (mul_nonpos_of_nonneg_of_nonpos lo)
  replace l : (j : ℝ) ≤ a := mod_cast l
  have pos (i : ℕ) : (0 : ℝ) ≤ i := i.cast_nonneg
  refine (X.Γ_exact p (((n + 1) * a) • -χ)).1.le ⟨mem (c := j) k (by simp) (pos j) (by nlinarith [pos n, pos a]), ?_⟩
  replace e : ∑ i ∈ u.support, X.unit (j • -χ - k • a • χ + i • a • χ) • u i = 0 := by
    simpa only [AddChar.map_add_eq_mul, mul_smul, AddChar.map_nsmul_eq_pow _ _ (a • χ), Finset.smul_sum, smul_zero] using
      congrArg (X.unit (j • -χ - k • a • χ) • ·) (show ∑ i ∈ u.support, X.unit (a • χ) ^ i • u i = 0 from e)
  rw [← Finset.sum_erase_add _ _ z, add_eq_zero_iff_neg_eq, sub_add_cancel] at e
  refine e ▸ neg_mem (sum_mem fun i o => ?_)
  rw [Finset.mem_erase] at o
  have lo : (k + 1 : ℝ) ≤ i := mod_cast (min i o.2).lt_of_ne' o.1
  have hi : (i : ℝ) < n := mod_cast not_le.1 (mt (m.2 i) (by simpa using o.2))
  simpa only [smul_neg, map_neg, neg_neg] using mem (c := i * a - j - k * a) (φ := j • -χ - k • a • χ + i • a • χ) (ψ := χ) i (fun G => by simp; ring)
    (by nlinarith [pos a]) (by nlinarith [pos a, pos k, pos j])

theorem Fits.norm_coeff (f : Fits X (h + h) χ a) (no : ¬Fits X (h + h) χ (a + 1)) (p : IsPolytope h) (ab : Ring.Absorbs X h) (le : seg χ ≤ h) {P : Polynomial X.Lim}
    (m : ∀ i, P.coeff i ∈ X.𝒜 h) : ‖P.coeff 0‖ ≤ 2 * 6 ^ d * ‖P.eval (X.unit ((a + 1) • χ))‖ := by
  obtain ⟨n, deg⟩ : ∃ n, P.natDegree = n := ⟨_, rfl⟩
  have v := ab.vol_pos
  have mem {u} (k : u ∈ polys (n + 1) (X.Γ h)) : times (Values K)ᵐᵒᵖ _ P u ∈ polys (2 * n + 1) (X.Γ (h + h)) := times_mem k (by omega) (m · h)
  let Φ := value (Values K)ᵐᵒᵖ X.Amb (X.unit ((a + 1) • χ)) ∘ₗ times _ _ P
  have ker : polys (n + 1) (X.Γ h) ⊓ Φ.ker ≤ polys (n + 1) (X.Γ h) ⊓ LinearMap.ker (times _ _ P) := fun u k => ⟨k.1, eq_zero_of_value (p.add p) no (mem k.1) k.2⟩
  have range : (polys (n + 1) (X.Γ h)).map Φ ≤ X.Γ (((2 * n * (a + 1) : ℕ) : ℝ) • seg χ + (h + h)) ⊓ (X.act (P.eval (X.unit ((a + 1) • χ)))).range := by
    rintro _ ⟨u, k, rfl⟩
    refine ⟨sum_mem fun i o => ?_, _, (value_times (fun _ => X.commute_unit ..) u).symm⟩
    have : (i : ℝ) ≤ 2 * n := mod_cast not_lt.1 (mt ((mem k).2 i) (by simpa using o))
    change X.unit _ ^ i • times _ _ P u i ∈ _
    rw [← AddChar.map_nsmul_eq_pow]
    refine smul_mem_Γ (X.unit_mem fun _ => le_rfl) ((mem k).1 i) fun G => add_le_add ?_ le_rfl
    simp only [map_nsmul, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]; push_cast
    have z : 0 ≤ seg χ G := Toric.seg_nonneg χ G
    grw [show G χ ≤ seg χ G from le_max_left .., this]
  have sum := (Rk.map_add_ker Φ (polys (n + 1) (X.Γ h))).ge
  have one := sub_nonneg.2 (rank_le_one (P.coeff 0))
  grw [Rk.mono_left ker, Rk.mono_left range, gauge_ker_times _ _ 0, gauge_polys, Rk_Γ, Rk_ker_le, Rk_range_le, f.vol_le p ab le, ← Nat.cast_smul_eq_nsmul ℝ 6, vol_nat_smul X p,
    Nat.cast_zero, ← Polynomial.coeff_zero_eq_eval_zero, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), show 2 * n + 1 ≤ 2 * (n + 1) by omega] at sum
  exact le_of_mul_le_mul_left (by push_cast at sum; linarith) (mul_pos n.cast_add_one_pos v)

theorem Fits.rich (f : Fits X (h + h) χ a) (no : q ≠ 0 → ¬Fits X (h + h) χ (a + 1)) (p : IsPolytope h) (ab : Ring.Absorbs X h) (le : seg (-χ) ≤ h)
    (narrow : Narrow X.toPads h θ N) (sub : V ⊆ N) (fin : V.Finite) {Λ : ℝ} (pos : 0 < Λ) :
    (excess K Λ V ∅ - (2 * 6 ^ d + 1) * θ) / (2 * 6 ^ d) ≤ excess K (Λ * (q + 1)) (powers (X.x ((a + 1) • χ)) q * V) ∅ := by
  obtain ⟨σ, y, unit, small, all⟩ := narrow
  have θ0 := (norm_nonneg y).trans small
  have one : (1 : ℝ) ≤ 2 * 6 ^ d := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by simp))
  refine le_excess_powers fin pos one fun j l v m => ?_
  obtain rfl | ne := eq_or_ne j 0
  · simpa using le_add_of_le_of_nonneg (le_mul_of_one_le_left (norm_nonneg (v 0)) one) (by positivity)
  have this i : ∃ b ∈ X.𝒜 h, y ∣ ev (diag late (v i)) * od σ - b := Submodule.span_induction (fun s m => all s (sub m)) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨b, m, x⟩ ⟨c, k, z⟩ => ⟨b + c, add_mem m k, by simpa only [map_add, add_mul, add_sub_add_comm] using dvd_add x z⟩)
    (fun c s _ ⟨b, m, x⟩ => ⟨b * ev (diag late (emb K _ c.unop)), by
      have := X.mul_mem m (X.axioms.move_mem GaussianFoundations.TestsBoundedBy.even (X.const_mem (.mk late fun _ => c.unop)))
      rwa [emb_mk, add_zero] at this, by
      simpa only [smul_eq, map_mul, sub_mul, (commute_evenEmbedding_oddEmbedding (diag late (emb K X.F c.unop)) σ).right_comm] using x.mul_right (ev (diag late (emb K _ c.unop)))⟩) (m i)
    (p := fun v _ => ∃ b ∈ X.𝒜 h, y ∣ ev (diag late v) * od σ - b)
  choose b mem dvd using this
  have near {v b} : y ∣ ev (diag late v) * od σ - b → |‖v‖ - ‖b‖| ≤ θ := fun ⟨c, e⟩ => by
    simpa [(evenEmbedding_apart_oddEmbedding ..).rank_mul, isUnit_iff_rank.1 unit] using (abs_norm_sub_norm_le (ev (diag late v) * od σ) b).trans (e ▸ (rank_mul_le_left y c).trans small)
  have lead := f.neg.norm_coeff (fun f => no (by omega) (neg_neg χ ▸ f.neg)) p ab le (P := ∑ i ∈ .range (j + 1), .monomial (j - i) (b i)) fun k => by
    rw [Polynomial.finsetSum_coeff]; exact sum_mem fun i _ => by rw [Polynomial.coeff_monomial]; split <;> simp [mem]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem j (by simp) fun i m n => Polynomial.coeff_monomial_of_ne _ (by simp at m; omega), Nat.sub_self,
    Polynomial.coeff_monomial_same, Polynomial.eval_finsetSum,
    Finset.sum_congr rfl (g := fun i => X.unit (j • (a + 1) • -χ) * (b i * X.unit (i • (a + 1) • χ))) fun i m => by
      rw [Polynomial.eval_monomial, (X.commute_unit ..).left_comm, ← AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow, sub_nsmul _ (Finset.mem_range_succ_iff.1 m)]; simp,
    ← Finset.mul_sum] at lead
  have sum := near (v := ∑ i ∈ .range (j + 1), X.x ((a + 1) • χ) ^ i * v i) (b := ∑ i ∈ .range (j + 1), b i * X.unit (i • (a + 1) • χ)) <| by
    simp only [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, map_mul, map_mul, ← map_ev, X.ev_x, ← X.unit_eq, mul_assoc, X.commute_unit, ← sub_mul]
    exact (dvd i).mul_right _
  grw [rank_mul_le_right, sub_le_iff_le_add.1 (abs_sub_le_iff.1 sum).2] at lead
  linarith [(abs_le.1 (near (dvd j))).2]

theorem Fits.exists_excess_tens_powers_le (f : Fits X (h + h) χ a) (p : IsPolytope h) (ab : Ring.Absorbs X h) (le : seg χ ≤ h) {e} (grows : Grows X.toPads h e) (long : M ≤ (q + 1) * (a + 1))
    (z : 0 < θ) (n : ℕ) : ∀ᶠ N in X.sections (n • (h + (M : ℝ) • seg χ)), ∃ μ ≥ 1, ∃ R : Ray K X.F (e θ) μ θ, Narrow X.toPads (θ • h) θ R.prod ∧
      excess K ((n + 1) * (q + 1) / θ * ((n + 6) ^ e θ * μ)) (tens N (powers (X.x ((a + 1) • χ)) q * R.prod)) ∅ ≤ 3 * θ := by
  obtain ⟨t, t0, low⟩ := ab
  obtain ⟨U, u, W, w, rays⟩ := eventually_prod_iff.1 ((X.tendsto_tens (D := (n + 2) • h) (D' := h + h)).eventually
    ((by module : (n + 4) • h = (n + 2) • h + (h + h)) ▸ grows θ z (n + 4)))
  obtain ⟨τ, inv, w⟩ := f.exists_unit w
  filter_upwards [X.eventually_finite _, X.axioms.eventually_denominator _ t0 z] with N fin den
  obtain ⟨i, u, grid, σ, -, unit, g, y, small, frac⟩ := (((X.tendsto_pad _).eventually u).and ((X.mem_grid χ).and den)).exists
  obtain ⟨μ, one, R, narrow, few⟩ := rays u w
  refine ⟨μ, one, R, narrow, ?_⟩
  let S := image2 (fun (j : ℕ) s => X.x (j • χ) * s) (Iic a) (X.pad ((n + 2) • h) i)
  have first : excess K ((n + 6) ^ e θ * μ) (tens S R.prod) ∅ ≤ θ :=
    (excess_le_of_denominator (g := 1) (y := 0) (A := tens (X.pad ((n + 2) • h) i) ((fun j : ℕ => X.x (j • χ) * τ) '' Iic a)) ((finite_Iic a).image2 _ (X.finite_pad ..)) inv
      (forall_mem_image2.2 fun j l s m => Submodule.mem_sup_left (subset_span ⟨_, mul_mem_tens m ⟨j, l, rfl⟩, by simp [mul_assoc, (X.commute_x ..).left_comm]⟩)) _).trans
      (by rw [norm_zero, zero_add]; convert few using 4; push_cast; ring)
  have second := Pigeon.excess_units (fun k : Fin ((n + 1) * (q + 1)) => k.1 • (a + 1) • χ) (N := tens S R.prod) (Λ := (n + 6) ^ e θ * μ) (c := (n + 1) * (q + 1) / θ)
    (S := tens (X.pad (n • (h + (M : ℝ) • seg χ) + t • X.H) i) (powers (X.x ((a + 1) • χ)) q * R.prod))
    (finite_tens (X.finite_pad ..) (((finite_Iic q).image _).mul (finite_prod R))) (fun x m => by
      obtain ⟨_, ⟨_, ⟨φ, ⟨inside, below⟩, rfl⟩, u, hu, rfl⟩, _, ⟨_, ⟨k', l', rfl⟩, v, hv, rfl⟩, rfl⟩ := mem_tens.1 m
      obtain ⟨k, l, j, l₂, ψ, near, rfl⟩ := exists_digits (q := n * (q + 1)) (a := a) (χ := χ) (φ := φ) (p.natCast_smul (n + 1)) fun G => (below G).trans <| by
        have : t * X.H G ≤ h G := low G
        have z : 0 ≤ seg χ G := Toric.seg_nonneg χ G
        simp; grw [long]; push_cast; linarith
      exact ⟨⟨k + k', by linarith [mem_Iic.1 l']⟩, _, mul_mem_tens ⟨j, l₂, _, ⟨_, ⟨ψ, ⟨(add_mem_cancel_left (add_mem (nsmul_mem (nsmul_mem grid _) _) (nsmul_mem grid _))).1 inside,
        fun G => (near G).trans (by simp; linarith [le G])⟩, rfl⟩, u, hu, rfl⟩, rfl⟩ hv, by
          simp only [← AddChar.map_nsmul_eq_pow, map_mul, X.ev_x, X.oddEmbedding_variety_scalar, (X.commute_x _ (ev u)).symm.mul_mul_mul_comm]
          simp only [← mul_assoc, ← AddChar.map_add_eq_mul]; congr 3; module⟩) (by positivity)
  grw [excess_le_of_denominator fin unit frac, small, second, first]
  simp only [Fintype.card_fin]; push_cast; field_simp; norm_num

theorem exists_step (d : ℕ) (e : ℝ → ℕ) : ∃ e' : ℝ → ℕ, ∀ {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {X : Variety K E d} {h} (φ : E),
    IsPolytope h → Ring.Absorbs X h → Grows X.toPads h e → Grows X.toPads (h + seg φ) e' := by
  suffices k : ∀ δ > (0 : ℝ), ∃ e', ∀ {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {X : Variety K E d} {h} (φ : E), IsPolytope h → Ring.Absorbs X h →
      Grows X.toPads h e → ∀ n : ℕ, ∀ᶠ N in X.sections (n • (h + seg φ)), ∃ μ ≥ 1, ∃ R : Ray K X.F e' μ δ,
        Narrow X.toPads (δ • (h + seg φ)) δ R.prod ∧ excess K ((n + 2) ^ e' * μ) (tens N R.prod) ∅ ≤ δ by
    choose! e' k using k
    exact ⟨e', fun φ p a g δ z => k δ z φ p a g⟩
  intro δ δ0
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (lt_min δ0 one_half_pos) (2 * 6 ^ d + 3)
  rw [lt_min_iff] at small
  have six : 0 < 6 ^ d * θ := by positivity
  obtain ⟨C, two, thin⟩ := ((eventually_ge_atTop 2).and ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_le_const δ0)).exists
  obtain ⟨A, A0, amplify⟩ := exists_amplify (e θ + 2) (η := (8 * 6 ^ d : ℕ)⁻¹) (by positivity) (Nat.cast_inv_le_one _) δ0
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (C * A / θ) one_lt_two
  refine ⟨1 + 3 * e θ + k + 2 * (e θ + 2), fun {K E} _ _ _ X h φ p ab grows n => ?_⟩
  obtain ⟨M, χ, le, le', eq⟩ : ∃ (M : ℕ) (χ : E), seg χ ≤ h ∧ seg (-χ) ≤ h ∧ seg φ = (M : ℝ) • seg χ := by
    obtain ⟨t, t0, low⟩ := ab
    have short (φ : E) : ∀ᶠ M : ℕ in atTop, seg ((M : ℚ)⁻¹ • φ) ≤ h := (exists_le_H X (Toric.isPolytope_seg φ)).elim fun c l =>
      ((tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).eventually_le_const t0).mono fun M k => by
        grw [Toric.seg_smul (by simp), l, ← low, smul_smul]; exact smul_le_smul_of_nonneg_right (by simpa [div_eq_inv_mul] using k) X.H_nonneg
    obtain ⟨M, z, a, b⟩ := ((eventually_ne_atTop 0).and ((short φ).and (short (-φ)))).exists
    exact ⟨M, _, a, by simpa using b, by rw [Toric.seg_smul (by simp)]; simp [z]⟩
  obtain ⟨a, f, no⟩ := exists_fits (ab.mono (le_add_of_nonneg_left ab.nonneg)).vol_pos χ M
  obtain ⟨q, lo, hi⟩ : ∃ q, q * (a + 1) ≤ M ∧ M ≤ (q + 1) * (a + 1) := ⟨_, M.div_mul_le_self _, by linarith [Nat.lt_div_mul_add (a := M) (b := a + 1) a.succ_pos]⟩
  obtain ⟨r, lo', hi'⟩ : ∃ r, r * C ≤ q ∧ q + 1 ≤ (r + 1) * C := ⟨_, q.div_mul_le_self _, by linarith [Nat.lt_div_mul_add (a := q) (b := C) (by positivity)]⟩
  rw [eq]
  filter_upwards [f.exists_excess_tens_powers_le p ab le grows hi θ0 n] with N ⟨μ, one, R, narrow, few⟩
  obtain ⟨W, twist, sub⟩ := exists_twist R (X.smul_x · ((a + 1) • χ)) r
  obtain ⟨R', sub'⟩ := amplify W (μ * (r + 1)) (by positivity) fun l j lt => by
    have := f.rich (q := r / 4 ^ l) (Λ := μ / 2 ^ (e θ * l)) (fun z => no (by
        have : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at z)
        have : 0 < q := by nlinarith
        nlinarith)) p ab le' (narrow.mono (fun G => mul_le_of_le_one_left (ab.nonneg G) (by linarith)) le_rfl)
      (by simpa using R.subset_prod (List.nodup_singleton (l, j))) (R.finite (l, j)) (by positivity)
    refine le_trans ?_ (this.trans (excess_mono ?_ (twist l j lt).ge le_rfl))
    · grw [← show 1 / 2 ≤ excess K (μ / 2 ^ (e θ * l)) (R.V (l, j)) ∅ - (2 * 6 ^ d + 1) * θ by linarith [R.rich lt, div_le_self θ0.le (one_le_pow₀ (n := l) one_le_two)]]
      push_cast; field_simp; norm_num
    have : (r + 1 : ℝ) ≤ ((r / 4 ^ l : ℕ) + 1) * 4 ^ l := by norm_cast; linarith [Nat.lt_div_mul_add (a := r) (b := 4 ^ l) (by positivity)]
    grw [this, add_mul _ 2 l, pow_add, pow_mul _ 2]; field_simp; norm_num
  replace sub := sub'.trans sub
  refine ⟨_, le_max_left .., Pigeon.raise R' (by positivity) le_add_self, ?_, le_trans (excess_mono ?_ (tens_mono le_rfl
    (sub.trans (mul_subset_mul_right (image_mono (Iic_subset_Iic.2 (by nlinarith)))))) le_rfl) (few.trans (by linarith))⟩
  · obtain ⟨σ, y, unit, norm, all⟩ := narrow
    refine ⟨σ, y, unit, by linarith, fun s m => ?_⟩
    obtain ⟨_, ⟨j, l, rfl⟩, s, mem, rfl⟩ := sub m
    obtain ⟨b, m, dvd⟩ := all s mem
    refine ⟨b * X.unit (j • (a + 1) • χ), mul_mem_𝒜 m (X.unit_mem fun _ => le_rfl) fun G => ?_, ?_⟩
    · have z : 0 ≤ seg χ G := Toric.seg_nonneg χ G
      have z' : 0 ≤ h G := ab.nonneg G
      have : (j * (a + 1 : ℕ) : ℝ) ≤ δ * M := by grw [mem_Iic.1 l, ← thin, ← lo, ← lo']; push_cast; field_simp; rfl
      simp only [map_nsmul, nsmul_eq_mul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_assoc]
      grw [show G χ ≤ seg χ G from le_max_left .., this, show θ ≤ δ by linarith]; linarith
    · dsimp only
      rw [← AddChar.map_nsmul_eq_pow, map_mul, map_mul, ← map_ev, X.ev_x, ← X.unit_eq, mul_assoc, X.commute_unit, ← sub_mul]
      exact dvd.mul_right _
  have n0 := n.cast_nonneg (α := ℝ)
  calc _ ≤ (n + 2) * ((r + 1) * C) / θ * (((n + 2) ^ 3) ^ e θ * μ) := by gcongr; exacts [one_le_two, mod_cast hi', by nlinarith [pow_nonneg n0 3]]
    _ = (n + 2) ^ (1 + 3 * e θ) * (C * A / θ) * (μ * (r + 1) / A) := by rw [← pow_mul]; field_simp; ring
    _ ≤ (n + 2) ^ (1 + 3 * e θ) * (n + 2) ^ k * (μ * (r + 1) / A) := by grw [big.le]; gcongr; linarith
    _ ≤ _ := by rw [← pow_add]; gcongr ?_ * ?_; exacts [pow_le_pow_right₀ (by linarith) le_self_add, le_max_right ..]

end FormsAsCovers.Sheaf.Growth
