import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Denominators

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite
open Submodule (span)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {K F L G ι : Type} [OpField K] [OpField F] [Consts K F] [OpField L] [OpField G] [Consts L G] [Fintype ι] {ε v : ℝ}

theorem Rk_push_le (ψ : K →+* L) (U V : Submodule Kᵐᵒᵖ (ι → K)) : Rk (Mx.push ψ U) (Mx.push ψ V) ≤ Rk U V := (Mx.Rk_push (by simp) U V).le

theorem exists_relations_nearly_spanned [Serves K F] [Serves L G] (c : Change K F L G) (s : ι → F) (y : F) (p : 0 < ε) : ∃ w : F, ‖w‖ ≤ ‖y‖ + ε ∧
    Rk ((ideal L (c.hom y)).comap (comb L (c.hom <| s ·))) (Mx.push c.j.toRingHom ((ideal K w).comap (comb K s))) ≤ .ofReal ε := by
  obtain ⟨u, reg⟩ := OpField.regular y
  obtain ⟨Λ, pos, large⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop (Fintype.card ι + ε)).eventually_le_const p)).exists
  let t a := (1 - y * u) * s a
  have small : excess K Λ (.range t) ∅ ≤ Fintype.card ι / Λ + ‖(0 : F)‖ := excess_le (by positivity) <| by
    simpa [mul_div_cancel₀ _ pos.ne'] using Rk_le_of_relations (V := t) (c := (0 : Matrix ι ι K)) (Y := ⊥) (by simp)
  obtain ⟨z, r, r0, le, best⟩ := exists_of_excess_lt (lt_add_of_pos_right (excess K Λ (.range t) ∅) (div_pos p pos))
  obtain ⟨w, a, b, l⟩ := Variety.exists_gcd y z
  rw [Submodule.span_empty, bot_sup_eq, ← Variety.range_comb, Rk.range_left] at le
  set U := Mx.push c.j.toRingHom ((ideal K z).comap (comb K t))
  set V := (ideal L (c.hom z)).comap (comb L (c.hom <| t ·))
  have sub : U ≤ V := Submodule.span_le.2 <| by
    rintro _ ⟨x, m, rfl⟩; simpa [V, c.const] using map_dvd c.hom (show z ∣ _ from m)
  replace le : Rk ⊤ U ≤ .ofReal (Λ * r) := le_trans (Rk.mono_left fun x _ => by
    classical
    convert sum_mem (t := .univ) fun a _ => (Mx.push c.j.toRingHom (⊤ : Submodule Kᵐᵒᵖ (ι → K))).smul_mem (op (x a)) (Submodule.subset_span ⟨Pi.single a 1, trivial, rfl⟩)
    ext; simp [Pi.single_apply]) ((Rk_push_le ..).trans le)
  have low : excess L Λ (.range (c.hom <| t ·)) ∅ ≤ (Rk ⊤ V).toReal / Λ + ‖c.hom z‖ := excess_le (by positivity) <| by
    rw [Submodule.span_empty, bot_sup_eq, ← Variety.range_comb, Rk.range_left, mul_div_cancel₀ _ pos.ne', ENNReal.ofReal_toReal (Rk.ne_top _ _)]
  rw [Set.range_comp' c.hom, c.excess _ (Set.finite_range _) _ pos, OpHom.rank_map] at low
  refine ⟨w, by rw [id, add_div] at large; rw [norm_zero] at small; linarith, le_trans (Rk.mono (X' := V) (Y' := U) ?_ (Submodule.span_mono (Set.image_mono ?_))) ?_⟩
  · refine fun x ⟨k, e⟩ => ⟨0, ?_⟩
    have : comb L (c.hom <| t ·) x = c.hom (1 - y * u) * comb L (c.hom <| s ·) x := by simp [t, Finset.mul_sum, mul_assoc]
    rw [this, e, ← mul_assoc, ← map_mul, one_sub_mul, reg]; simp
  · refine fun x ⟨k, e⟩ => ⟨z * k + y * (u * comb K s x), ?_⟩
    have : comb K t x = (1 - y * u) * comb K s x := by simp [t, Finset.mul_sum, mul_assoc]
    rw [mul_add, ← mul_assoc w, ← mul_assoc w, a, b, ← e, this]; noncomm_ring
  replace le := ENNReal.toReal_le_of_le_ofReal (by positivity) le
  rw [← Rk.add_of_le le_top sub, ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _)] at le
  have : r < ((Rk ⊤ V).toReal + ε) / Λ := by rw [add_div]; linarith
  exact (ENNReal.le_ofReal_iff_toReal_le (Rk.ne_top _ _) p.le).2 (by linarith [(lt_div_iff₀ pos).1 this])

def Shares (f : F →+* G) (x : I → G) : Prop := ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ y, ‖y‖ ≤ ε ∧ f y ∣ x q

namespace Shares
variable {f : F →+* G} {x z : I → G}

theorem zero : Shares f 0 := fun _ p => .of_forall fun _ => ⟨0, by simp [p.le]⟩

theorem dvd (h : Shares f x) (e : ∀ q, x q ∣ z q) : Shares f z := fun ε p => (h ε p).mono fun q => .imp fun _ => .imp_right (·.trans (e q))

theorem add (h : Shares f x) (k : Shares f z) : Shares f (x + z) := fun ε p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ ⟨⟨a, p, s⟩, b, q, t⟩ =>
  let ⟨y, u, v, l⟩ := Variety.exists_gcd a b; ⟨y, by linarith, dvd_add ((map_dvd f ⟨_, u.symm⟩).trans s) ((map_dvd f ⟨_, v.symm⟩).trans t)⟩

theorem sub (h : Shares f x) (k : Shares f z) : Shares f (x - z) := sub_eq_add_neg x z ▸ h.add (k.dvd fun _ => dvd_rfl.neg_right)

theorem map (h : Shares f x) (g : G →+* G) : Shares (g.comp f) (g <| x ·) := fun ε p => (h ε p).mono fun _ => .imp fun _ => .imp_right (map_dvd g)

theorem mono {g : F →+* G} (h : Shares f x) (e : ∀ y, ∃ w, g w = f y) : Shares g x := fun ε p => (h ε p).mono fun _ ⟨y, l, k⟩ =>
  let ⟨w, e⟩ := e y; ⟨w, by rwa [← norm_hom g, e, norm_hom], e ▸ k⟩

theorem mul (h : Shares f x) (c : ∀ q y, Commute (z q) (f y)) : Shares f (z * x) := fun ε p => (h ε p).mono fun q ⟨y, l, k, e⟩ =>
  ⟨y, l, z q * k, (congrArg _ e).trans ((c q y).left_comm k)⟩

end Shares

variable (c : Change K F L G) (κ : I → ℕ)

def IsNullModuloBase (x : I → G) : Prop := ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ y a, ‖y‖ ≤ ε ∧ ‖a‖ ≤ ε ∧ ev (c.hom y) ∣ cut L G (κ q) * x q * emb L G (1 - a)

variable {c κ} {x z : I → G}

theorem IsNullModuloBase.congr (h : IsNullModuloBase c κ x) (t : I → F) (k : Shares (ev.comp c.hom.toRingHom) fun q => z q - ev (c.hom (t q)) * x q) : IsNullModuloBase c κ z :=
  fun ε p => by
  filter_upwards [h _ (half_pos p), k.mul (z := (cut L G <| κ ·)) (fun _ _ => (commute_evenEmbedding_oddEmbedding ..).symm) _ (half_pos p)] with q ⟨y, a, l, s, h⟩ ⟨w, m, k⟩
  obtain ⟨u, e, f, n⟩ := Variety.exists_gcd (t q * y) w
  refine ⟨u, a, by linarith [rank_mul_le_right (t q) y], by linarith, ?_⟩
  replace h := mul_dvd_mul_left (ev (c.hom (t q))) h
  rw [← map_mul, ← map_mul] at h
  convert dvd_add ((map_dvd ev (map_dvd c.hom ⟨_, e.symm⟩)).trans h)
    (((map_dvd ev (map_dvd c.hom ⟨_, f.symm⟩)).trans k).mul_right (emb L G (1 - a)))
  simp only [Pi.mul_apply, mul_sub, sub_mul, ← mul_assoc, (commute_evenEmbedding_oddEmbedding ..).eq, add_sub_cancel]

theorem isOldNull_of_mk [Serves K F] [Serves L G] {A B : I → Set F} (h : IsStable K tripleUltrafilter κ B v) (v0 : 0 ≤ v) (pos : ∀ q, 0 < κ q)
    (fin : ∀ᶠ q in tripleUltrafilter, (A q ∪ B q).Finite) (near : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, excess K (κ q) (A q) (B q) ≤ ε)
    (m : ∀ q, x q ∈ span Lᵐᵒᵖ (ev '' (c.hom '' (A q ∪ B q)))) (e : Ambient.mk L tripleUltrafilter κ x = 0) : IsNullModuloBase c κ x := fun ε p => by
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt p (3 * v + 7)
  have vz := mul_nonneg v0 z.le
  filter_upwards [fin, near _ (half_pos z), h.dimLe.near z, (Ambient.mk_eq_zero.1 e).eventually_lt_const z,
    ((h (v + 1) (by positivity)).const_mul (v + 1)).eventually_const_le (u := v - 2 * η)
    (by rw [min_eq_right (div_le_one_of_le₀ (by simp) (by positivity)), mul_div_cancel₀ _ (by positivity)]; linarith)] with q fin near ⟨a, la, few⟩ size many
  obtain ⟨b, r, r0, le, lb⟩ := exists_of_excess_lt (near.trans_lt (half_lt_self z))
  obtain ⟨y, ia, ib, l⟩ := exists_ideal_sup K a b
  have κ0 : (0 : ℝ) < κ q := mod_cast pos q
  have old : Rk (span Kᵐᵒᵖ (A q ∪ B q)) (ideal K y) ≤ .ofReal (κ q * (v + 2 * η)) := by
    refine (Rk.triangle _ (span _ (B q) ⊔ ideal K y) _).trans ?_
    rw [Submodule.span_empty, bot_sup_eq] at few
    grw [Rk.sup_self, Submodule.span_union, Rk.sup_le_add, Rk.eq_zero (le_sup_left (a := span Kᵐᵒᵖ (B q))), add_zero, (Rk.anti_right (sup_le_sup_left ib _)).trans le,
      (Rk.anti_right ia).trans few, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    gcongr .ofReal (_ * ?_); linarith [norm_nonneg b]
  have new := Rk_image_le c.j.toRingHom c.hom.toAddMonoidHom (by simp [c.const]) (A q ∪ B q) (Y := ideal K y) (Y' := span _ ∅ ⊔ ideal L (c.hom y))
    fun _ m => Submodule.mem_sup_right (map_dvd c.hom m)
  obtain ⟨k, lk, mem⟩ := Variety.exists_of_Rk_lt (r := ε) <| (Free.Rk_le_size (η := 2 * η) (fin.image c.hom) (pos q) v0 (y := c.hom y) (by rw [OpHom.rank_map]; linarith)
    ((Rk_fat_le_inv_mul ..).trans ((mul_le_mul_right (new.trans old) _).trans_eq (by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ κ0.ne'])))
    (by grw [c.excess _ fin _ (by positivity), many]; gcongr; simp) (m q) size).trans_lt ((ENNReal.ofReal_lt_ofReal_iff p).2 (by linarith))
  exact ⟨y, k, by linarith, lk.le, by simpa [mul_sub, mul_assoc] using Free.mem_fat_iff_ev_dvd.1 mem⟩

end FormsAsCovers.Summit.Near
