import Gln.GaussianModel.SteinbergForms.Variety.Frames.Kernels

namespace SteinbergForms.Lam.Diag
open GaussianFoundations GaussianFoundations.Galois Maass Cell Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Frames Ω G P} {T T' : Frame Ω G P} {ψ φ χ χ' C : Cell G}
  {w : Width}

def Listed (S : Set (Frame Ω G P)) : Prop := ∀ (w : Width) (ψ C : Cell G), C ≠ 0 → ∃ (n : ℕ) (x : Fin n → P), ∀ t : Width, t.Pos → ∀ T ∈ S, ∀ T' ∈ S,
  Disjoint T.sites T'.sites → T.width + T'.width = t * w → T.space ⊓ T'.space ⊓ ⨅ j, T.D T' (t • ψ) ⊔ T.K (x j) (t • C) ⊓ T'.space ≤ T.D T' (t • ψ)

variable (S) in
structure Layered : Prop where
  bound : 0 < S.bound
  nhd : S.nhd ∈ 𝓝 1
  D_inf_le {T T' ψ A B C} : S.Fits T ψ → S.Fits T' ψ → Disjoint T.sites T'.sites → ∀ x, A ≤ C → InGraphs ψ (C - A) B →
    T.D T' ψ ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K x B
  le_D_sup {T T' ψ A B C} : S.Fits T ψ → S.Fits T' ψ → Disjoint T.sites T'.sites → S.Fits T C → ∀ x, Margin ψ (C - A) B →
    T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space

namespace Layered
variable (h : Layered S)
include h

theorem fits (f : S.Fits T ψ) (l : φ ≤ ψ) : S.Fits T φ :=
  ⟨f.mem, (supp_subset l).trans f.small, (smul_le_smul_of_nonneg_left (peak_mono l) h.bound.le).trans f.wide⟩

theorem thin_fits (p : w.Pos) : ∀ᶠ C in G.thin, ∀ t : Width, t.Pos → ∀ T ∈ S.frames, T.width = t * w → S.Fits T (t • C) := by
  filter_upwards [Cell.thin_support h.nhd, thin_peak_le (p.smul (inv_pos.2 h.bound))] with C s l t q T m e
  refine ⟨m, (supp_scale_subset ..).trans s, ?_⟩
  rw [peak_scale q, e, ← mul_smul_comm]; exact mul_le_mul_of_nonneg_left ((le_inv_smul_iff_of_pos h.bound).1 l) q.le

theorem excess_diagonal_le_area_sub (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) (c : S.Fits T C) (a : χ.Inside φ) (l : φ ≤ ψ) (b : ψ.Inside χ') (x) :
    exc (T.D T' φ) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) ≤ exc T.space (T.K x C) * (T'.unit * (χ'.area - χ.area)) := by
  refine thin_layer_induction C.zero_le (p := fun C => exc _ (_ ⊔ T.K x C ⊓ _) ≤ exc _ (T.K x C) * _)
    (by simp [T.K_zero, excess_eq_zero₂.2 (le_sup_of_le_right (a := T.D T' ψ) (T.D_le T' φ)), -sup_of_le_right]) ?_
  filter_upwards [a.inGraphs, b.margin_right] with α i m A B u _ ab bc thin ih
  have lo := h.D_inf_le (h.fits f l) (h.fits f' l) d x ab ((i.about u).mono le_rfl thin le_rfl)
  have hi := h.le_D_sup f f' d (h.fits c bc) x ((m.about u).mono le_rfl thin le_rfl)
  have le := about_mono (a.le.trans (l.trans b.le)) u
  have r (χ) := Frame.excess_layer_box d x ab x χ
  have s (χ) : T.K x B ⊓ T'.space ⊔ T.K x A ⊓ T'.K x χ ≤ T.K x A ⊓ T'.space := sup_le (by gcongr) (inf_le_inf_left _ (T'.K_le ..))
  have k {X N Y Z M M' : Ω.Sub Unit} (n : N ≤ X) (lo : X ⊓ Y ≤ M) (hi : M' ≤ N ⊔ Z) (l : M' ≤ M) :
      exc X (N ⊔ Z) ≤ exc X (N ⊔ Y) + (rk M - rk M') := by
    have : X ⊓ (N ⊔ Y) ≤ N ⊔ M := by rw [inf_comm, sup_inf_assoc_of_le _ n, inf_comm]; gcongr
    have a := excess_mono₃ this (le_refl (N ⊔ Z))
    grw [excess_sup_le₂ N M, excess_eq_zero₂.2 le_sup_left, excess_mono₃ (le_refl M) hi, excess_of_ge₂ l] at a
    linarith [excess_triangle₄ X (X ⊓ (N ⊔ Y)) (N ⊔ Z), excess_of_ge₂ (inf_le_left : X ⊓ (N ⊔ Y) ≤ X), excess_eq_rank_sub_rank_inf₂ X (N ⊔ Y)]
  replace k := k (Y := T.K x A ⊓ T'.space) (T.D_anti T' l) ((inf_le_inf_left _ inf_le_left).trans lo) (sup_le le_sup_right hi) (by gcongr)
  have e := mul_le_mul_of_nonneg_left (T'.exc_le x le) (exc_nonneg (T.K x A) (T.K x B))
  simp only [excess_of_ge₂ (s _), excess_of_ge₂ (Frame.K_le ..), excess_of_ge₂ (T'.K_anti x le), excess_of_ge₂ (T.K_anti x ab), area_about] at r e ih ⊢
  linarith [r (χ.about u), r (χ'.about u)]

variable (k : Listed S.frames)
include k

theorem exists_excess_thin_layer_le (p : w.Pos) (w') (ψ : Cell G) {ε} (e : 0 < ε) : ∃ δ > 0, ∀ t : Width, t.Pos → ∀ T T', S.Fits T (t • ψ) →
    S.Fits T' (t • ψ) → Disjoint T.sites T'.sites → T.width = t * w → T'.width = t * w' →
      exc (T.D T' (t • ψ.lower δ)) (T.D T' (t • ψ)) ≤ T.unit * T'.unit * G.vol t ^ 2 * ε := by
  obtain ⟨C, z, c⟩ := (Cell.thin_ne_zero.and (h.thin_fits p)).exists
  obtain ⟨n, x, k⟩ := k (w + w') ψ C z
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt e (n * C.area * 2)
  obtain ⟨δ, r, lo⟩ := ψ.exists_lower_area q
  obtain ⟨χ, out, -, -, hi⟩ := ψ.exists_outside univ_mem q
  obtain ⟨δ', r', i⟩ := (ψ.inside_lower r).exists_between
  refine ⟨δ', r', fun t p T T' f f' d e e' => ?_⟩
  have := T.unit_pos; have := T'.unit_pos; have := G.vol_pos p
  have l (j) : exc (T.D T' (t • ψ.lower δ')) (T.D T' (t • ψ) ⊔ T.K (x j) (t • C) ⊓ T'.space) ≤ T.unit * (t • C).area * (T'.unit * (G.vol t * (2 * η))) := by
    have := exc_nonneg T.space (T.K (x j) (t • C))
    grw [h.excess_diagonal_le_area_sub f f' d (c t p T f.mem e) (i.scale p) (scale_mono t (ψ.lower_le_self _)) (out.scale p), area_scale p χ, area_scale p (ψ.lower δ), ← mul_sub,
      show χ.area - (ψ.lower δ).area ≤ 2 * η by linarith, T.excess_space_le₂]
  refine (excess_mono₃ le_rfl (k t p T f.mem T' f'.mem d (by rw [e, e', mul_add]))).trans ?_
  grw [excess_inf_le₂, excess_eq_zero₂.2 (Frame.D_le ..), excess_iInf_le_sum l (hasSum_fintype _), ← small.le]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, area_scale p]; linarith

theorem boxed (w w' : Width) (ψ : Cell G) : ∀ ε > 0, ∃ (n : ℕ) (A B : Fin n → Cell G), (∀ j, InGraphs ψ (A j) (B j)) ∧ ∀ t : Width, t.Pos →
    ∀ T T', S.Fits T (t • ψ) → S.Fits T' (t • ψ) → Disjoint T.sites T'.sites → T.width = t * w → T'.width = t * w' → ∃ x : Fin n → P,
      exc (T.space ⊓ T'.space ⊓ univ.inf fun j => T.box T' (x j) (t • A j) (t • B j)) (T.D T' (t • ψ)) ≤ ε * (rk T.space * rk T'.space) := by
  intro ε e
  by_cases p : w.Pos ∧ w'.Pos; swap
  · exact ⟨0, 0, 0, nofun, fun t q T T' _ _ _ e e' => (p ⟨fun j => pos_of_mul_pos_right ((T.width_pos j).trans_eq (congrFun e j)) (q j).le,
      fun j => pos_of_mul_pos_right ((T'.width_pos j).trans_eq (congrFun e' j)) (q j).le⟩).elim⟩
  obtain ⟨δ, q, layer⟩ := h.exists_excess_thin_layer_le k p.1 w' ψ (mul_pos e (mul_pos (G.vol_pos p.1) (G.vol_pos p.2)))
  obtain ⟨η, r, i⟩ := (ψ.inside_lower q).exists_between
  obtain ⟨A, z, a, m, i⟩ := (Cell.thin_ne_zero.and ((h.thin_fits p.1).and (i.margin_right.and (ψ.thin_inGraphs r)))).exists
  obtain ⟨n, x, k⟩ := k (w + w') (ψ.lower δ) A z
  refine ⟨n, _, _, fun _ => i, fun t q T T' f f' d e e' => ⟨x, ?_⟩⟩
  have s := scale_mono t (ψ.lower_le_self δ)
  refine (excess_mono₃ (le_trans ?_ (k t q T f.mem T' f'.mem d (by rw [e, e', mul_add]))) le_rfl).trans ((layer t q T T' f f' d e e').trans_eq ?_)
  · refine inf_le_inf_left _ (le_iInf fun j => (Finset.inf_le (mem_univ j)).trans (sup_le le_sup_right ?_))
    exact T.K_zero (x j) ▸ h.le_D_sup (h.fits f s) (h.fits f' s) d (a t q T f.mem e) (x j) (by simpa using m.scale t)
  rw [T.rk_space, T'.rk_space, e, e', G.vol_mul, G.vol_mul]; ring

end Layered
end SteinbergForms.Lam.Diag
