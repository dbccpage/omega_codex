import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Solutions
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.CutDegree

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {k' : SubField Ω'} {K J : Ω.Sub Unit} {B C M W X Y : Sys Ω} {e δ Λ : ℝ} {j : ℕ}

inductive IsPower (B : Sys Ω) : ℕ → Ω.Sub Unit → Prop
  | zero : IsPower B 0 ⊤
  | succ {j : ℕ} {K J : Ω.Sub Unit} : IsPower B j K → Indep K J → sys ⊤ J = B → IsPower B (j + 1) (K ⊓ J)

theorem IsSol.step (h : IsSol k (K ⊓ J) e C Y) (i : Indep K J) (w : W.IsSub k (sys ⊤ J)) (y : 0 < Y.rank) : ∃ D d, d ≤ e ∧ 0 ≤ d ∧ IsSol k K ((1 + W.size) * d) D Y ∧
    ∀ M : Sys Ω, k M.source → ∀ Λ ≥ 0, (C * M).raw k Λ + (C * W * M).raw k Λ ≤ (D * M).raw k Λ + Λ * ((W.size * d + e - d) * Y.rank * M.rank) := by
  obtain ⟨N, A, rfl, n, a⟩ := Cut.exists_rep Y ![K, J]
  obtain ⟨⟨nK, nJ⟩, aK, aJ⟩ : (Indep N K ∧ Indep N J) ∧ Indep A K ∧ Indep A J := ⟨⟨n 0, n 1⟩, a 0, a 1⟩
  obtain ⟨C, c, l, x, rfl⟩ := h.exists_on (nK.symm.inf_left nJ.symm).symm (aK.symm.inf_left aJ.symm).symm
  obtain ⟨T, t, oJ, o⟩ : ∃ T : Set Site, T.Countable ∧ On T J ∧ ∀ z, On Tᶜ (![N, A, K] z) := by
    obtain ⟨S, o, o'⟩ := Indep.exists_common (X := ![N, A, K]) (Y := fun _ : Unit => J) (by simp [Fin.forall_fin_succ, nJ, aJ, i])
    obtain ⟨T, t, p⟩ := GaussianFoundations.exists_on J
    exact ⟨T ∩ Sᶜ, t.mono Set.inter_subset_left, On.inter p (o' ()), fun z => On.mono (o z) (by grind)⟩
  obtain ⟨U, u, -, oU, rfl⟩ : ∃ U, k U ∧ True ∧ (∃ S, On S U ∧ On S J ∧ S.Countable ∧ ∀ z, On Sᶜ (![N, A, K] z)) ∧ sys U J = W := by
    obtain ⟨S, s, p⟩ := Site.exists_large (Filter.eventually_all.2 fun z => eventually_on (![N, A, K] z))
    obtain ⟨U, u, -, oU, e⟩ := Petridis.exists_sub_off (U := S ∩ Tᶜ) w (s.mono Set.inter_subset_left) (Class.top _) (On.mono oJ (by grind))
    obtain ⟨R, r, a, b⟩ := Sys.exists_sites U J
    exact ⟨U, u, trivial, ⟨R ∩ (S ∩ Tᶜ)ᶜ, On.inter a oU, On.inter b (On.mono oJ (by grind)), r.mono Set.inter_subset_left,
      fun z => On.mono (On.inter (p z) (o z)) (by grind)⟩, e⟩
  clear n a o oJ t h w
  obtain ⟨T, oU, oJ, t, o⟩ := oU
  obtain ⟨E, c', l', oE, same, x'⟩ : ∃ E, k E ∧ E ≤ N ∧ On Tᶜ E ∧ sys E A = sys C A ∧ exc E (A ⊔ K) = exc C (A ⊔ K) := by
    obtain ⟨g, f, p⟩ := exists_perm_off_family t o fun _ : Unit => C
    obtain ⟨f, f', f''⟩ : perm g N = N ∧ perm g A = A ∧ perm g K = K := ⟨f 0, f 1, f 2⟩
    exact ⟨perm g C, by simpa, by rw [← f]; simpa, p (), by simpa only [f'] using sys_perm g C A, by simpa only [Hom.map_sup, f', f''] using (perm g).excess_hom_eq C (A ⊔ K)⟩
  obtain ⟨oA, oK⟩ : On Tᶜ A ∧ On Tᶜ K := ⟨o 1, o 2⟩
  rw [← compl_compl T] at oU oJ
  have new : exc (E ⊓ U) (A ⊔ K) = exc C (A ⊔ K) * rk U := x' ▸ excess_inf_eq_mul_rk₂ oE (Class.sup _ oA oK) oU
  simp only [Sys.rank_sys, Sys.size_sys] at y ⊢
  obtain ⟨d, q⟩ : ∃ d, d * exc N A = exc C (A ⊔ K) := ⟨_, div_mul_cancel₀ _ y.ne'⟩
  refine ⟨_, d, le_of_mul_le_mul_right (by grw [q, ← x, inf_le_left]) y, nonneg_of_mul_nonneg_left (q ▸ exc_nonneg ..) y,
    ⟨E ⊓ U ⊔ C, N, A, nK, aK, by in_class, sup_le (inf_le_left.trans l') l, by linear_combination excess_sup_le₂ (E ⊓ U) C (A ⊔ K) + new - (1 + rk U) * q, rfl, rfl⟩, fun M m Λ p => ?_⟩
  have loss : exc (E ⊓ U ⊓ (A ⊔ C)) (A ⊔ J) ≤ (rk U * d + e - d) * exc N A := by
    have h₁ := excess_le_add_inf₂ (E ⊓ U ⊓ (A ⊔ C)) (A ⊔ J) (A ⊔ K)
    have h₂ := excess_inf_eq_add₂ (A ⊔ C) (A ⊔ K) (A ⊔ J)
    have h₃ : exc (A ⊔ C) ((A ⊔ K) ⊓ (A ⊔ J)) ≤ exc C (A ⊔ K ⊓ J) := by grw [← sup_inf_le, excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, zero_add]
    linear_combination h₁ - h₂ + h₃ + x + new + (1 - rk U) * q + excess_mono₃ (inf_le_left (a := E ⊓ U) (b := A ⊔ C)) (le_refl (A ⊔ K)) +
      excess_mono₃ (inf_le_inf_right (A ⊔ K) (inf_le_right (a := E ⊓ U) (b := A ⊔ C))) (le_refl (A ⊔ J)) + excess_mono₃ (le_sup_right (a := A) (b := C)) (le_refl (A ⊔ K))
  have := M.rank_nonneg
  rw [show sys C A * sys U J = _ from same ▸ sys_mul oE oA oU oJ]
  grw [← loss, ← Sys.mul_add_quot c p le_sup_right A M, Sys.mul_le_add_inf (k.inf c' u) m p (A ⊔ J) (A ⊔ C), ← add_assoc,
    Sys.unnormalizedHull_mul_mono p (le_sup_left (a := E ⊓ U) (b := C)) le_rfl M]

namespace IsPower

theorem poisson (p : IsPower B j K) (h : IsSol k K e C Y) (w : W.IsSub k B) (y : 0 < Y.rank) (m : k M.source) (l : 0 ≤ Λ) (e0 : 0 ≤ e) (n : ℕ) :
    ∑ i ∈ range (n + 1), j.choose i * (C * (W ^ i * M)).raw k Λ ≤ (Y * M).raw k Λ + (1 + 2 * W.size) ^ j * e * (Λ * Y.rank * M.rank) := by
  have r0 := W.rank_nonneg; have r := W.rank_le_size; have s0 := r0.trans r; have := M.rank_nonneg
  induction p generalizing C e with
  | zero => simpa [sum_range_succ'] using ((h.isSub.mul_right m).raw_le_raw l).trans (le_add_of_nonneg_right (by positivity))
  | @succ j K J _ i b next =>
    obtain ⟨D, d, le, d0, sol, step⟩ := h.step i (b ▸ w) y
    have pascal (f : ℕ → ℝ) (n) : ∑ i ∈ range (n + 1), (j + 1).choose i * f i + j.choose n * f (n + 1) = ∑ i ∈ range (n + 1), j.choose i * (f i + f (i + 1)) := by
      induction n with
      | zero => simp
      | succ n h => rw [sum_range_succ _ (n + 1), sum_range_succ _ (n + 1), ← h, Nat.choose_succ_succ']; push_cast; ring
    have total : ∑ i ∈ range (n + 1), W.rank ^ i * j.choose i ≤ (1 + 2 * W.size) ^ j := by
      refine le_trans ?_ (pow_le_pow_left₀ (a := W.rank + 1) (by positivity) (by linarith) j)
      simp only [add_pow, one_pow, mul_one]
      exact sum_le_hasSum (L := .unconditional ℕ) _ (fun _ _ => by positivity) (hasSum_sum_of_ne_finset_zero fun i h => by simp [Nat.choose_eq_zero_of_lt (show j < i by simpa using h)])
    have := sub_nonneg.2 le
    refine ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Sys.unnormalised_nonneg l))).trans_eq (pascal (fun i => (C * (W ^ i * M)).raw k Λ) n)).trans <|
      (sum_le_sum (g := fun i => j.choose i * (D * (W ^ i * M)).raw k Λ + W.rank ^ i * j.choose i * ((W.size * d + (e - d)) * (Λ * Y.rank * M.rank))) fun i _ => ?_).trans ?_
    · have := step _ (Sys.source_mem_mul (Cut.source_pow w.source i) m) Λ l
      rw [Sys.rank_mul, Sys.rank_pow, mul_assoc C, ← mul_assoc W, ← pow_succ'] at this
      linear_combination (j.choose i : ℝ) * this
    grw [sum_add_distrib, ← sum_mul, total, next sol (by positivity), pow_succ]
    linear_combination 2 * W.size * (1 + 2 * W.size) ^ j * (Λ * Y.rank * M.rank) * le

theorem rk_eq (p : IsPower B j K) : rk K = (1 - B.rank) ^ j := by
  induction p with
  | zero => simp
  | succ _ i b h => simp [i.rk_inf, h, ← b, excess_of_ge₂, pow_succ]

theorem tilt_le (p : IsPower B j K) (h : Height k F) (f : F B.kernel) (l : 0 ≤ Λ) : F K ∧ tiltHt Λ (h.emb K) ≤ j * B.rank * h.tilt B Λ := by
  induction p with
  | zero => exact ⟨Class.top _, by rw [h.emb.map_top, tiltHt_neutral l Neutral.top]; simp⟩
  | @succ j K J _ i b q =>
    subst b
    rw [Sys.kernel_mem_sys] at f
    have := h.excess_mul_tilt_eq_tiltHt k.top f l
    rw [h.emb.map_top, top_inf_eq] at this
    rw [h.emb.map_inf q.1 f, Nat.cast_succ]; rw [Sys.rank_sys] at q ⊢
    exact ⟨F.inf q.1 f, by linarith [q.2, tiltHt_inf_le l (h.emb K) (h.emb J)]⟩

theorem map (p : IsPower B j K) (φ : SitedFieldEmbedding Ω Ω') : IsPower (φ.sysMap B) j (φ K) := by
  induction p with
  | zero => simpa using .zero
  | succ _ i b h => rw [Hom.map_inf]; exact h.succ (i.imp fun _ h => ⟨φ.on h.1, φ.on h.2⟩) (by simp [← b, SitedFieldEmbedding.sysMap_sys])

theorem covers [Complete Ω] {σ θ : ℝ} {r} {s : Finset ℕ} (p : IsPower B j K) (h : IsSol k K e C Y) (rich : k.Rich) (w : W.IsSub k B) (w0 : 0 < W.rank) (y : Y.Over k F) (e0 : 0 ≤ e)
    (σ0 : 0 < σ) (θ0 : 0 ≤ θ) (share : σ * Y.rank ≤ C.rank) (ge : ∀ i ∈ s, r ≤ i) (sum : 1 - θ ≤ σ * ∑ i ∈ s, j.choose i * W.rank ^ i) :
    Sys.Covers k (θ + (1 + 2 * W.size) ^ j * e) Y (C * W ^ r) := fun M m Λ l => by
  obtain ⟨n, sub⟩ := s.exists_nat_subset_range
  have src := Sys.source_mem_mul (Sys.source_mem_mul h.isSub.source (Cut.source_pow w.source r)) m.source
  have h0 := Sys.hull_nonneg (X := C * W ^ r * M) (k := k) l; have := m.pos; have := y.pos; have := C.rank_nonneg
  have all := (sum_le_sum_of_subset_of_nonneg (sub.trans (range_mono n.le_succ)) fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Sys.unnormalised_nonneg l)).trans
    (p.poisson h w y.pos m.source l e0 n)
  replace all : (∑ i ∈ s, j.choose i * W.rank ^ i) * (σ * Y.rank * M.rank * (C * W ^ r * M).hull k Λ) ≤ _ := le_trans (by
    rw [sum_mul]
    refine sum_le_sum fun i mem => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (ge i mem)
    grw [show C * (W ^ (r + i) * M) = C * W ^ r * M * W ^ i by rw [pow_add]; ac_rfl, ← Sys.unnormalizedHull_le_mul rich src (Cut.source_pow w.source i) l, ← Sys.rank_mul_hull src l, share]
    apply le_of_eq; simp only [Sys.rank_mul, Sys.rank_pow]; ring) all
  rw [← Sys.rank_mul_hull (Sys.source_mem_mul y.source m.source) l, Sys.rank_mul] at all
  refine le_of_mul_le_mul_left (a := Y.rank * M.rank) ?_ (by positivity)
  linear_combination all + Y.rank * M.rank * ((C * W ^ r * M).hull k Λ * sum + θ * Sys.hull_le src l)

end IsPower

theorem isPower_of_knife {V : Sys Ω} {J : Fin j → Ω.Sub Unit} (b : Maass.Knife k V J) (s : Finset (Fin j)) : IsPower (V.fill k) #s (s.inf J) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons l s n h =>
    rw [inf_cons, card_cons, inf_comm]
    exact h.succ (Cut.indep_inf fun m i => b.indep l m (by grind)).symm (b.copy l)

theorem IsSol.tilt_le (c : IsSol k K e C X) (h : Height k F) (x : X.Over k F) (f : F K) (p : 0 ≤ Λ) (m : ℕ) : C.rank ≤ (rk K + e) * X.rank ∧
    m * (C.rank * h.tilt C (Λ / 2 ^ m)) ≤ X.rank * (m * (rk K * h.tilt X Λ + 2 * Λ * e) + 6 * (h.tilt X Λ + tiltHt Λ (h.emb K))) := by
  obtain ⟨C, N, A, i, i', c, l, err, rfl, rfl⟩ := c
  have ⟨n, a, _⟩ := Sys.over_sys.1 x
  have fn := h.le n; have fc := h.le c
  obtain ⟨T, -, o, oN, oA⟩ := exists_apart K N A i i'
  rw [← compl_compl T] at o
  have ker : N ⊓ (A ⊔ K) ≤ N ⊓ A ⊔ N ⊓ K := by simpa using (kernel_inf_sup (M := ⊤) oN oA (Class.top _) o).le
  constructor
  · have := excess_le_add_inf₂ C A (A ⊔ K)
    grw [inf_le_inf_right _ l, ker, excess_sup_le₂, excess_eq_zero₂.2 inf_le_right, excess_inf_eq_mul_rk₂ oN oA o] at this
    simp only [Sys.rank_sys]; linarith
  replace err : exc C (N ⊓ A ⊔ K) ≤ e * exc N A := by grw [← err, ← excess_inf_right_of_le₂ l (A ⊔ K), ker, inf_le_right (b := K)]
  rw [← h.emb.exc_apply_apply fc (Class.sup _ (F.inf fn a) f), h.emb.map_sup (F.inf fn a) f, h.emb.map_inf fn a] at err
  have le := h.emb.mono fc fn l
  have := Varieties.Growth.tiltHt_cut (h.neutral n) (h.neutral c) le inf_le_left (h.on fn oN) (Class.inf _ (h.on fn oN) (h.on a oA)) (h.on f o) p m
  rw [← inf_assoc, inf_eq_left.2 le, excess_self_inf₃, h.emb.exc_apply_apply fn a, h.emb.rk_eq f, ← h.excess_mul_tilt_eq_tiltHt n a p, ← h.excess_mul_tilt_eq_tiltHt c a (by positivity)] at this
  simp only [Sys.rank_sys]
  linarith [mul_le_mul_of_nonneg_left err (mul_nonneg m.cast_nonneg p)]

variable (k) in
def Spans (δ : ℝ) (X Y : Sys Ω) : Prop := ∃ M N A Z, k M ∧ k Z ∧ M ≤ N ∧ N ≤ M ⊔ Z ∧ exc Z A ≤ δ * exc N A ∧ sys M A = X ∧ sys N A = Y

theorem Spans.covers (h : Spans k δ X Y) (p : 0 < X.rank) : Sys.Covers k δ X Y := fun P o Λ l => by
  obtain ⟨M, N, A, Z, m, z, le, span, small, rfl, rfl⟩ := h
  rw [Sys.rank_sys] at p
  have q := excess_mono₃ le (le_refl A); have := o.pos; have := p.trans_le q
  have sum := (le_add_of_nonneg_right (Sys.unnormalised_nonneg l)).trans (Change.preHull_mul_submodular (k := k) l M A Z A P)
  grw [← Sys.unnormalizedHull_mul_mono l span (sup_idem A).le P, Sys.raw_le_mul_rank (X := sys Z A * P) (Sys.source_mem_mul (by simpa) o.source) l,
    ← Sys.rank_mul_hull (X := sys M A * P) (Sys.source_mem_mul (by simpa) o.source) l] at sum
  rw [Sys.hull_eq_div]
  simp only [Sys.rank_mul, Sys.rank_sys] at sum ⊢
  have := Sys.hull_nonneg (X := sys M A * P) (k := k) l
  exact (div_le_iff₀ (by positivity)).2 (by linear_combination sum + Λ * P.rank * small + P.rank * (sys M A * P).hull k Λ * q)

variable {φ : SitedFieldEmbedding Ω Ω'} (c : ∀ {K : Ω.Sub Unit}, k K → k' (φ K))
include c

theorem Spans.map (h : Spans k δ X Y) : Spans k' δ (φ.sysMap X) (φ.sysMap Y) := by
  obtain ⟨M, N, A, Z, m, z, le, span, small, rfl, rfl⟩ := h
  exact ⟨φ M, φ N, φ A, φ Z, c m, c z, φ.mono le, by simpa using φ.mono span, by simpa, (φ.sysMap_sys ..).symm, (φ.sysMap_sys ..).symm⟩

theorem isSub_map (h : X.IsSub k Y) : (φ.sysMap X).IsSub k' (φ.sysMap Y) := by
  obtain ⟨M, N, A, m, le, rfl, rfl⟩ := h
  exact ⟨φ M, φ N, φ A, c m, φ.mono le, (φ.sysMap_sys ..).symm, (φ.sysMap_sys ..).symm⟩

theorem incl_map (h : Sys.Incl k δ X Y) : Sys.Incl k' δ (φ.sysMap X) (φ.sysMap Y) := by
  obtain ⟨Q, N, A, N', A', q, z, e, rfl, l, d⟩ := h
  exact ⟨φ Q, φ N, φ A, φ N', φ A', c q, by simpa [← rk_eq_zero] using z, by simpa [SitedFieldEmbedding.sysMap_sys] using congrArg φ.sysMap e, (φ.sysMap_sys ..).symm, φ.mono l,
    by simpa only [← Hom.map_inf, ← Hom.map_sup, Emb.dist_eq, Emb.excess_hom_eq, SitedFieldEmbedding.rank_sysMap] using d⟩

end RankTwoForms.Same.Cuts
