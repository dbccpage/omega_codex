import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.VanishingDefectShort
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Defs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Defs

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss
open scoped NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {N A N' A' : F.Sub Unit} {S : Set Site}

theorem excess_inf_of_le₇ {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b : α} (h : a ≤ b) (c : α) : exc a (b ⊓ c) = exc a c := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 h]

theorem excess_value₃ {Ω : Lin} [Ranked Ω] (x : Spec F Ω) (N A : F.Sub Unit) : exc (x N) (x (N ⊓ A)) = exc N A := by
  rw [excess_of_ge₂ (x.mono inf_le_left), x.rk_eq, x.rk_eq, excess_eq_rank_sub_rank_inf₂]

theorem value_kernel {Ω : Lin} [Ranked Ω] (x : Spec F Ω) (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A')
    (h : exc N A * exc N' A' ≤ exc (x (N ⊓ N')) (x (N ⊓ A ⊔ N' ⊓ A'))) : x (N ⊓ N' ⊓ (A ⊔ A')) = x (N ⊓ N') ⊓ x (N ⊓ A ⊔ N' ⊓ A') := by
  rw [← excess_inf_sup_of_on_compl₂ n a n' a', excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, x.rk_eq, ← RankTwoForms.inf_inf_sup n a n' a'] at h
  rw [← RankTwoForms.inf_inf_sup n a n' a']; exact x.map_inf_of_rk (by linarith)

theorem excess_value_mul₂ {Ω : Lin} [Tensor Ω] (x : Galois.Point F Ω) (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') :
    exc (x (N ⊓ N')) (x (N ⊓ A ⊔ N' ⊓ A')) = exc N A * exc N' A' := by
  rw [x.map_inf_of_indep (by sites), x.map_sup_of_indep (by sites), excess_inf_sup_of_on_compl₂ (x.on n) (x.on (by sites)) (x.on n') (x.on (by sites)),
    excess_value₃ x.toSpec, excess_value₃ x.toSpec]

theorem le_value (z : B.Pt) {Y} (c : k N) (l : Y ≤ B.c N) : z.j Y ≤ z.x N := z.const c ▸ z.j.mono l

section
variable (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A')
include n a n' a'

theorem share_kernel (z : B.Pt) {V} (l : V ≤ z.x (N ⊓ N')) : exc V (z.x (N ⊓ N' ⊓ (A ⊔ A'))) = exc V (z.x (N ⊓ A) ⊔ z.x (N' ⊓ A')) := by
  rw [show z.x _ = _ from value_kernel z.x.toSpec n a n' a' (excess_value_mul₂ z.x n a n' a').ge, excess_inf_of_le₇ l, z.x.map_sup_of_indep (by sites)]

theorem short_kernel (w : B.Arc) {V} (l : V ≤ w.x (N ⊓ N')) (t) : short V (w.x (N ⊓ N' ⊓ (A ⊔ A'))) t = short V (w.x (N ⊓ A) ⊔ w.x (N' ⊓ A')) t := by
  obtain q | q := le_or_gt t 0
  · simp only [short_of_nonpos q]
  rw [← w.x.map_sup_of_indep (Q := N ⊓ A) (by sites), short_eq q.le, short_eq q.le, excMod_eq_excess _ _ q, excMod_eq_excess _ _ q,
    ← excess_inf_of_le₇ ((redMod t).mono l) (redMod t (w.x (_ ⊔ _)))]
  congr 2
  exact value_kernel ((redMod t).comp w.x).toSpec n a n' a'
    ((excess_value_mul₂ (Galois.Point.comp red w.x) n a n' a').ge.trans ((red_le_excMod _ _ q).trans_eq (excMod_eq_excess _ _ q)))

end

variable (ζ : B.Pt)

structure Fits (N A : F.Sub Unit) (Y : B.κ.Sub Unit) (e : ℝ) (v : B.Arc → ℝ → ℝ) : Prop where
  const : k N
  pos : 0 < exc N A
  le : Y ≤ B.c N
  share : exc (ζ.j Y) (ζ.x (N ⊓ A)) = (1 - e) * exc N A
  short (w : B.Arc) (t) : short (w.j Y) (w.x (N ⊓ A)) t = v w t * exc N A

def Has (U : Sys F) (e : ℝ) (v : B.Arc → ℝ → ℝ) : Prop := ∃ N A Y, sys N A = U ∧ Fits ζ N A Y e v

def GeneratesAndVanishes (h : Set (B.Arc × ℝ≥0)) (U : Sys F) (s e : ℝ) : Prop := ∃ e₀ v, Has ζ U e₀ v ∧ e₀ ≤ e ∧ ∀ p ∈ h, v p.1 (s * p.2) ≤ e * (s * p.2)

variable {ζ} {Y : B.κ.Sub Unit} {U U' : Sys F} {e e₀ e₁ s t θ : ℝ} {v v₀ v₁ : B.Arc → ℝ → ℝ}

theorem exists_fits (ζ : B.Pt) (c : k N) (p : 0 < exc N A) (l : Y ≤ B.c N) : ∃ e v, Fits ζ N A Y e v :=
  ⟨1 - exc (ζ.j Y) (ζ.x (N ⊓ A)) / exc N A, _, c, p, l, by field_simp; ring, fun _ _ => (div_mul_cancel₀ _ p.ne').symm⟩

theorem Fits.copy (f : Fits ζ N A Y e v) (g) : Fits ζ (perm g N) (perm g A) (perm g Y) e v where
  const := by simpa using f.const
  pos := by simpa using f.pos
  le := by rw [B.c.map_perm g f.const]; exact (perm g).mono f.le
  share := by simpa only [← Hom.map_inf, SitedFieldEmbedding.map_perm, Galois.Point.map_perm, Emb.excess_hom_eq] using f.share
  short w t := by simpa only [← Hom.map_inf, SitedFieldEmbedding.map_perm, Galois.Point.map_perm, Emb.excess_hom_eq, short_perm] using f.short w t

namespace Has

theorem exists_fits (h : Has ζ (sys N A) e v) : ∃ Y, Fits ζ N A Y e v := by
  obtain ⟨_, _, Y, q, f⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 q
  exact ⟨_, f.copy g⟩

theorem exists_off (h : Has ζ U e v) (c : S.Countable) : ∃ N A Y, sys N A = U ∧ Fits ζ N A Y e v ∧ On Sᶜ N ∧ On Sᶜ A ∧ On Sᶜ Y := by
  obtain ⟨N, A, Y, rfl, f⟩ := h
  obtain ⟨T, t, n, a, y⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on Y)))
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  have := On.image n g; have := On.image a g; have := On.image y g
  exact ⟨_, _, _, sys_perm g N A, f.copy g, by sites, by sites, by sites⟩

theorem isOver (h : Has ζ U e v) : U.Over k ⊤ := let ⟨_, _, _, q, f⟩ := h; q ▸ Sys.over_sys.2 ⟨f.const, trivial, f.pos⟩

theorem nonneg (h : Has ζ U e v) : 0 ≤ e := by
  obtain ⟨N, A, Y, -, f⟩ := h
  have := excess_mono₃ (le_value ζ f.const f.le) (le_refl (ζ.x (N ⊓ A)))
  rw [f.share, excess_value₃ ζ.x.toSpec] at this; nlinarith [f.pos]

theorem short_nonneg (h : Has ζ U e v) (w t) : 0 ≤ v w t :=
  let ⟨_, _, _, _, f⟩ := h; nonneg_of_mul_nonneg_left (f.short w t ▸ Radius.short_nonneg) f.pos

theorem short_le (h : Has ζ U e v) (w) (p : 0 ≤ t) : v w t ≤ t := by
  obtain ⟨N, A, Y, -, f⟩ := h
  rw [← mul_le_mul_iff_left₀ f.pos, ← f.short, short_eq p]
  obtain rfl | p := p.eq_or_lt
  · simp
  grw [reducedExcess_le_excess _ _ p, le_value w.toPt f.const f.le, excess_value₃ w.x.toSpec]

theorem ratio (h : Has ζ U e₀ v) {w} (p : 0 ≤ θ) (l : θ ≤ t) (q : v w t ≤ e * t) : v w θ ≤ e * θ := by
  obtain rfl | p := p.eq_or_lt
  · simpa using h.short_le w le_rfl
  obtain ⟨N, A, Y, -, f⟩ := h
  rw [← mul_le_mul_iff_left₀ f.pos, ← f.short, short_eq (by linarith), mul_comm e, mul_assoc, mul_le_mul_iff_right₀ (by linarith)] at q ⊢
  exact (excMod_mono _ _ l).trans q

theorem bot (u : U.Over k ⊤) : Has ζ U 1 0 := ⟨_, _, ⊥, U.sys_source, u.source, u.pos, bot_le, by simp [exc], by simp⟩

theorem top (u : U.Over k ⊤) : ∃ v, Has ζ U 0 v :=
  ⟨_, _, _, _, U.sys_source, u.source, u.pos, le_rfl, by rw [← ζ.const u.source, excess_value₃ ζ.x.toSpec]; simp, fun _ _ => (div_mul_cancel₀ _ u.pos.ne').symm⟩

theorem step (h : Has ζ U e v) (h₀ : Has ζ U' e₀ v₀) (h₁ : Has ζ U' e₁ v₁) : ∃ e' v', Has ζ (U * U') e' v' ∧ e' ≤ e₁ + e * e₀ ∧ ∀ w t θ,
    v' w (t + θ) ≤ v₀ w (t + θ) + v₁ w t + v w θ ∧ (0 < θ → v' w (t + θ) ≤ v₀ w (t + θ) + v₁ w t + v₁ w (t + θ) / θ * v w θ) := by
  obtain ⟨N', A', rfl⟩ := U'.exists_rep
  obtain ⟨Y₀, f₀⟩ := h₀.exists_fits
  obtain ⟨Y₁, f₁⟩ := h₁.exists_fits
  obtain ⟨S, s, n', a', y₀, y₁⟩ := Site.exists_large ((eventually_on N').and <| (eventually_on A').and <| (eventually_on Y₀).and (eventually_on Y₁))
  obtain ⟨N, A, Y, rfl, f, n, a, y⟩ := h.exists_off s
  rw [← compl_compl S] at n' a' y₀ y₁
  generalize Sᶜ = T at n a y n' a' y₀ y₁
  have b : On T (N ⊓ A) := by sites
  have b' : On Tᶜ (N' ⊓ A') := by sites
  have r := excess_inf_sup_of_on_compl₂ n a n' a'
  have p := mul_pos f.pos f₀.pos
  have c : k (N ⊓ N') := k.inf f.const f₀.const
  have l : Y ⊓ Y₁ ⊔ B.c N ⊓ Y₀ ≤ B.c (N ⊓ N') := by
    rw [B.c.map_inf_of_indep f.const f₀.const (by sites)]; exact sup_le (inf_le_inf f.le f₁.le) (inf_le_inf_left _ f₀.le)
  obtain ⟨e', v', g⟩ := Radius.exists_fits (A := A ⊔ A') ζ c (r ▸ p) l
  refine ⟨e', v', ⟨_, _, _, (sys_mul n a n' a').symm, g⟩, ?_, fun w t θ => ?_⟩
  · have q := g.share
    rw [share_kernel n a n' a' ζ (le_value ζ c l), Hom.map_sup, Hom.map_inf, Hom.map_inf, ← ζ.const f.const, r] at q
    have u := excess_inf_sup_of_on_compl₂ (ζ.j.on y) (ζ.x.on b) (ζ.j.on y₁) (ζ.x.on b')
    have u' := excess_inf_sup_of_on_compl₂ (ζ.x.on n) (Class.sup _ (ζ.j.on y) (ζ.x.on b)) (ζ.j.on y₀) (ζ.x.on b')
    have z : exc (ζ.x N) (ζ.j Y ⊔ ζ.x (N ⊓ A)) = e * exc N A := by
      have := f.share
      rw [excess_of_ge₂ (sup_le (le_value ζ f.const f.le) (ζ.x.mono inf_le_left))]; rw [exc] at this
      simp only [excess_eq_rank_sub_rank_inf₂ N, Spec.rk_eq] at this ⊢; linarith
    rw [f.share, f₁.share] at u; rw [z, f₀.share] at u'
    generalize ζ.x (N ⊓ A) = C, ζ.x (N' ⊓ A') = C', ζ.x N ⊓ ζ.j Y₀ = Q at q u u'
    have m := excess_mono₃ (le_refl Q) (show ζ.j Y ⊓ ζ.j Y₁ ⊔ (C ⊔ C') ≤ ζ.j Y ⊔ C ⊔ C' by order)
    rw [u', exc.eq_1 Q, sup_left_comm Q, ← sup_assoc _ Q] at m; rw [exc] at q u
    exact le_of_mul_le_mul_right (by nlinarith [mul_nonneg (mul_nonneg h.nonneg h₁.nonneg) p.le]) p
  have key (d) (k : ∀ u ∈ Set.Icc 0 θ, Radius.short (w.j Y₁) (w.x (N' ⊓ A')) (t + u) ≤ Radius.short (w.j Y₁) (w.x (N' ⊓ A')) t + d * exc N' A' * u) :
      v' w (t + θ) ≤ v₀ w (t + θ) + v₁ w t + d * v w θ := by
    have u := short_inf_le (w.j.on y) (w.x.on b) (w.j.on y₁) (w.x.on b') k
    have u' := short_inf_le (θ := 0) (c := 0) (t := t + θ) (w.x.on n) (w.x.on b) (w.j.on y₀) (w.x.on b') (by simp)
    have z := (excess_mono₃ (le_value w.toPt f.const f.le) le_rfl).trans_eq (excess_value₃ w.x.toSpec N A)
    rw [f.short, f₁.short] at u; rw [excess_value₃ w.x.toSpec, f₀.short, add_zero] at u'
    have q : v' w (t + θ) * (exc N A * exc N' A') ≤ _ := le_trans (by
      rw [← r, ← g.short, short_kernel n a n' a' w (le_value w.toPt c l), Radius.short, Hom.map_sup,
        lat_sup (by rw [← Hom.map_sup, w.trivial]), Hom.map_inf, Hom.map_inf, ← w.const f.const]
      exact len_sup_le ..) (add_le_add u u')
    exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_right z (mul_nonneg (h₁.short_nonneg w t) f₀.pos.le)]) p
  refine ⟨by simpa using key 1 fun u m => (short_add_le m.1).trans (by
    grw [le_value w.toPt f₁.const f₁.le, excess_value₃ w.x.toSpec, one_mul]; exact m.1), fun q => key _ fun u m => ?_⟩
  exact (short_add_le_of_le q m).trans_eq (by rw [f₁.short w (t + θ)]; ring)

theorem words (h : Has ζ U e₀ v) (le : e₀ ≤ e) : ∀ n j : ℕ, ∃ e' v', Has ζ (U ^ n) e' v' ∧ e' ≤ 3 ^ n * e ^ j ∧
    ∀ w θ, 0 < θ → v w θ ≤ e * θ → ∀ i l : ℕ, i + j + l ≤ n + 1 → v' w (i * θ) ≤ 3 ^ n * e ^ l * (i * θ)
  | n, 0 => have := h.nonneg.trans le
    ⟨_, _, bot (h.isOver.pow n), by simpa using one_le_pow₀ (by norm_num), fun _ _ _ _ _ _ _ => by simp only [Pi.zero_apply]; positivity⟩
  | 0, j + 1 => by
    have := h.nonneg.trans le
    obtain ⟨v', q⟩ := top (ζ := ζ) (h.isOver.pow 0)
    exact ⟨_, _, q, by positivity, fun w _ _ _ i _ _ => by simpa [show i = 0 by omega] using q.short_le w le_rfl⟩
  | n + 1, j + 1 => by
    have p := h.nonneg.trans le
    obtain ⟨a₀, v₀, h₀, b₀, c₀⟩ := h.words le n j
    obtain ⟨a₁, v₁, h₁, b₁, c₁⟩ := h.words le n (j + 1)
    obtain ⟨e', v', g, b, c⟩ := h.step h₀ h₁
    refine ⟨e', v', pow_succ' U n ▸ g, ?_, fun w θ q m i l s => ?_⟩
    · have := h₀.nonneg
      grw [b, le, b₀, b₁]; rw [pow_succ, pow_succ]; nlinarith [show 0 ≤ 3 ^ n * e ^ j * e by positivity]
    obtain _ | i := i
    · simpa using g.short_le w le_rfl
    obtain _ | l := l
    · exact (g.short_le w (by positivity)).trans (le_mul_of_one_le_left (by positivity) (by simpa using one_le_pow₀ (by norm_num)))
    have := h₁.short_nonneg w (↑(i + 1) * θ)
    have k := (c w (i * θ) θ).2 q
    rw [← add_one_mul, ← Nat.cast_add_one] at k
    grw [k, m, c₀ w θ q m (i + 1) (l + 1) (by omega), c₁ w θ q m i (l + 1) (by omega), c₁ w θ q m (i + 1) l (by omega)]
    refine le_of_eq_of_le ?_ (sub_le_self _ (show 0 ≤ 3 ^ n * e ^ (l + 1) * θ by positivity))
    push_cast; field_simp; ring

end Has

namespace GeneratesAndVanishes
variable {h : Set (B.Arc × ℝ≥0)}

theorem zero (u : U.Over k ⊤) : GeneratesAndVanishes ζ h U 0 0 := let ⟨v, q⟩ := Has.top u; ⟨_, v, q, le_rfl, fun p _ => by simpa using q.short_le p.1 le_rfl⟩

theorem mono (d : GeneratesAndVanishes ζ h U s e) (p : 0 ≤ t) (l : t ≤ s) (m : e ≤ e₁) : GeneratesAndVanishes ζ h U t e₁ :=
  let ⟨_, _, q, a, b⟩ := d; ⟨_, _, q, a.trans m, fun o n => (q.ratio (by positivity) (by gcongr) (b o n)).trans (by gcongr)⟩

theorem mul (d : GeneratesAndVanishes ζ h U s e) (d' : GeneratesAndVanishes ζ h U' t e) (p : 0 ≤ s + t) : GeneratesAndVanishes ζ h (U * U') (s + t) (2 * e) := by
  obtain ⟨_, _, q, a, b⟩ := d
  obtain ⟨_, _, q', a', b'⟩ := d'
  obtain ⟨_, _, g, c, d⟩ := q.step (.bot q'.isOver) q'
  refine ⟨_, _, g, by linarith, fun o m => ?_⟩
  have := q.nonneg.trans a
  have := (d o.1 (t * o.2) (s * o.2)).1
  rw [← add_mul, add_comm t] at this; simp only [Pi.zero_apply] at this
  linarith [b o m, b' o m, show 0 ≤ e * ((s + t) * o.2) by positivity]

theorem pow (d : GeneratesAndVanishes ζ h U s e) (p : 0 ≤ s) {n i j : ℕ} (l : i + j + j ≤ n + 1) : GeneratesAndVanishes ζ h (U ^ n) (i * s) (3 ^ n * e ^ j) := by
  obtain ⟨_, _, q, a, b⟩ := d
  obtain ⟨_, _, g, c, d⟩ := q.words a n j
  refine ⟨_, _, g, c, fun o m => ?_⟩
  rw [mul_assoc _ s]
  obtain z | z := (mul_nonneg p o.2.2).eq_or_lt
  · simpa [show s * o.2 = 0 from z.symm] using g.short_le o.1 le_rfl
  · exact d _ _ z (b o m) i j l

end GeneratesAndVanishes
end SteinbergRankThree.Frobenius.Radius
