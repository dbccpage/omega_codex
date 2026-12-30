import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.RoofTransfer
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Langton
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Multiplication

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {η : Valuation 𝒞 x} {ι : Type} [Finite ι] {b c ε : ℝ}

namespace Metric
variable {X Y : η.Metric} {N : K.Sub Unit} {A : 𝓕.Fn.Sub Unit} {Λ : η.L.Mod Unit}

def HasDepth (X : η.Metric) (b : ℝ) : Prop := ∀ N A Λ, X.IsRepresentedBy₃ N A Λ → twist b Λ ≤ lat (η.old N) ∧ twist b (lat (η.old N)) ≤ Λ

theorem IsRepresentedBy₃.hasDepth (h : X.IsRepresentedBy₃ N A Λ) (l : twist b Λ ≤ lat (η.old N)) (l' : twist b (lat (η.old N)) ≤ Λ) : X.HasDepth b := fun _ _ _ k => by
  obtain ⟨g, rfl, rfl, rfl⟩ := h.exists_perm k
  simpa only [move_twist, move_lat, SitedFieldEmbedding.map_perm] using And.intro ((move_le_move_iff (g := g)).2 l) ((move_le_move_iff (g := g)).2 l')

theorem HasDepth.mul (h : X.HasDepth b) (k : Y.HasDepth c) : (X * Y).HasDepth (b + c) := by
  obtain ⟨N, A, Λ, N', A', Λ', S, -, n, _, _, n', _, _, i, j⟩ := exists_pair X Y
  have := η.old.on n; have := η.old.on n'
  obtain ⟨_, _⟩ := h _ _ _ i; obtain ⟨_, _⟩ := k _ _ _ j
  apply (i.mul j S).hasDepth <;> rw [Hom.map_inf, ← lat_mul_lat, ← twist_twist, ← mul_twist, ← twist_mul] <;> gcongr

theorem eventually_hasDepth (X : η.Metric) : ∀ᶠ b : ℝ in atTop, ∀ m : ℕ, (X ^ m).HasDepth (m * b) := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  filter_upwards [h.comm.1.eventually, h.comm.2.eventually] with b l l' m
  induction m with
  | zero => apply IsRepresentedBy₃.one.hasDepth <;> simp
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul (h.hasDepth l l')

theorem exists_lattice_off {S : Set Site} (e : (base X).1 = sys (𝓕.const N) A) (s : S.Countable) (n : On Sᶜ N) (a : On Sᶜ A) :
    ∃ Λ, Lies Sᶜ Λ ∧ X.IsRepresentedBy₃ N A Λ := by
  obtain ⟨Λ, h⟩ := exists_of_base e
  obtain ⟨T, t, n', a', l⟩ := exists_sites N A Λ
  obtain ⟨g, f, d⟩ := exists_perm_disjoint (S := T ∩ Sᶜ) (t.mono Set.inter_subset_left) t s (by sites)
  refine ⟨_, Lies.compl (Lies.image l g) d, ?_⟩
  simpa only [On.fixed (On.inter n' n) f, On.fixed (On.inter a' a) f] using h.copy g

end Metric

open Valuation.Metric

theorem Carries.exists_product {S U V : Set Site} {R N A B N₁ A₁ N' A' Γ M J Λ₀ D E κ} {Q X X' Y : η.Metric} {M₀ : LocalActionSystems 𝒞 x}
    (car : η.Carries R (A ⊔ A₁) A' Λ₀ Γ (4 * ε * exc (𝓕.const (N ⊓ N₁)) (A ⊔ A₁))) (q : Q.IsRepresentedBy₃ N A B) (x₀ : X.IsRepresentedBy₃ N₁ A₁ (twist (-b) (lat (η.old N₁))))
    (y₀ : Y.IsRepresentedBy₃ N' A' Γ) (hM : M₀.1 = sys (𝓕.const M) J) (same : base X' = base X * M₀) (depth : X'.HasDepth b)
    (rk : exc (𝓕.const N') A' = exc (𝓕.const (N ⊓ N₁)) (A ⊔ A₁)) (wide : ∀ g : x.unif.group, (g • Q).Wide κ ε) (k : 0 < κ) (b0 : 0 ≤ b) (e : 0 < ε)
    (le : D ≤ N ⊓ N₁) (le₀ : Λ₀ ≤ twist (-b) B ⊓ sub (η.old D))
    (few₀ : gens (twist (-b) B ⊓ sub (η.old D)) Λ₀ ≤ ε * κ * (exc (𝓕.const (N ⊓ N₁)) (A ⊔ A₁) * exc (𝓕.const M) J))
    (few : gens (B ⊓ sub (η.old (N₁ ⊓ M))) (B ⊓ sub (η.old (N₁ ⊓ M)) ⊓ sub (η.old D) ⊔ E) ≤ ε * κ * exc (𝓕.const (N ⊓ (N₁ ⊓ M))) (A ⊔ (A₁ ⊔ J)))
    (deep : ∀ g, lack (η.modAt g E) (η.modAt g (twist (1 + (b + b)) (B ⊓ sub (η.old (N₁ ⊓ M)))) ⊔ sub (η.embAt g (A ⊔ (A₁ ⊔ J)))) ≤
      ε * exc (𝓕.const (N ⊓ (N₁ ⊓ M))) (A ⊔ (A₁ ⊔ J)))
    (s : S.Countable) (su : Disjoint S U) (sv : S ⊆ V) (uv : U ⊆ V) (n : On S N) (a : On S A) (lB : Lies S B) (n₁ : On U N₁) (a₁ : On U A₁) (n' : On V N')
    (a' : On V A') (lΓ : Lies V Γ) (r : On V R) (l₀ : Lies V Λ₀) (m : On Vᶜ M) (j : On Vᶜ J) :
    ∃ Y' : η.Metric, base Y' = base Y * M₀ ∧ ∀ g : x.unif.group, Maps (13 * ε * κ) (13 * ε) (g • Q * g • X') (g • Y') ∧
      |(g • Y').weight - (g • Y).weight - ((g • X').weight - (g • X).weight)| ≤ 16 * ε * (b + b) * x.unif.scale g := by
  have := η.old.on n₁; have := η.old.on m
  have mi := η.is_plain hM
  have x₁ := x₀.mul mi U
  obtain ⟨Λ', l', x'⟩ := exists_lattice_off (X := X') (.trans (by rw [same, map_mul, base_plain]) x₁.base_eq) s (by sites) (by sites)
  obtain ⟨up, lo⟩ := depth _ _ _ x'
  rw [twist_mul, lat_mul_lat, ← Hom.map_inf] at x₁
  have := η.old.on (show On Sᶜ (N₁ ⊓ M) by sites)
  have x₂ := q.mul x₁ S
  have eq : B * twist (-b) (lat (η.old (N₁ ⊓ M))) = twist (-b) (B ⊓ sub (η.old (N₁ ⊓ M))) := by rw [mul_twist, mul_lat]
  have rank : (Q * (X * η.plain M₀)).rank = exc (𝓕.const (N ⊓ N₁)) (A ⊔ A₁) * exc (𝓕.const M) J := by
    rw [← mul_assoc, rank_mul, (q.mul x₀ S).rank_eq, mi.rank_eq]
  have car := car.mul r (by sites) a' l₀ lΓ m j
  rw [mul_assoc (4 * ε), ← rank, sup_assoc A] at car
  rw [← x₂.rank_eq] at few deep
  refine (car.exists_metric (b := b + b) (E := twist (-b) E) x₂ (q.mul x' S) (y₀.mul mi V) ?_ (fun g => ?_) k (add_nonneg b0 b0) ?_
    (mul_le_mul_of_apart le_rfl (twist_le_iff.1 up)) ?_ ?_ fun g => ?_).imp fun Y' ⟨same, h⟩ => ⟨by rw [same, map_mul, base_plain], fun g => ⟨?_, ?_⟩⟩
  · rw [rank, rank_mul, y₀.rank_eq, mi.rank_eq, rk]
  · simp only [smul_mul' g Q]; exact ⟨(wide g).mul k _, (wide g).mul k _⟩
  · rw [eq, mul_lat]; grw [le₀, le.trans inf_le_right]; simp only [Hom.map_inf, twist_sub, inf_assoc, le_rfl]
  · rw [← mul_twist, twist_twist, add_neg_cancel_right]; exact mul_le_mul_of_apart le_rfl lo
  · have bd : B ≲ ball 0 := q.comm.1.trans (by simp)
    have l : twist (-b) (B ⊓ sub (η.old (N₁ ⊓ M)) ⊓ sub (η.old D)) ≤ twist (-b) B ⊓ sub (η.old D) ⊓ sub (η.old M) := by
      grw [inf_le_right (a := N₁), inf_right_comm]; simp only [Hom.map_inf, twist_sub, le_rfl]
    rw [eq, mul_lat]
    grw [gens_le_lack le_rfl, lack_triangle _ (twist (-b) (B ⊓ sub (η.old (N₁ ⊓ M)) ⊓ sub (η.old D) ⊔ E)), lack_twist,
      lack_eq_gens _ _ (bd.mono inf_le_left le_sup_right), few, Hom.map_sup, lack_sup_right, l, lack_inf_right,
      lack_eq_gens _ _ ((twist_within_iff.2 bd).mono inf_le_left le_sup_right), few₀, ← rank]
    exact le_of_eq (by ring)
  · grw [← deep g, ← lack_twist (x.unif.scale g * -b) (η.modAt g E), eq, twist_twist, twist_comm _ (-b), η.modAt_twist g _ (-b), η.modAt_twist g _ (-b),
      Hom.map_sup (twist _), twist_sub]
  · obtain ⟨r, _, _, _, _, _, _, R, p₁, p₂, p₃, p₄⟩ := smul_mul' g Q _ ▸ (h g).1
    have := (g • Q * g • X').rank_pos
    exact ⟨r, _, _, _, _, _, _, R, p₁, p₂, p₃.trans (by gcongr; norm_num), p₄⟩
  · simpa only [smul_mul', weight_mul, ← plain_smul, weight_plain, add_zero, add_sub_add_left_eq_sub] using (h g).2

variable (η ι) in
theorem exists_carried {n : ℕ} (n0 : n ≠ 0) : ∃ θ > 0, ∀ C > 0, ∀ ε > 0, ∃ δ ∈ Set.Ioc 0 ε, ∀ (P X Y : LocalActionSystems 𝒞 x) (M : ι → LocalActionSystems 𝒞 x) (X' : ι → η.Metric) (κ b : ℝ),
    𝓕.AtLevel n P.1 → 0 < κ → 0 ≤ b → (1 - δ) * κ < P.1.hull 𝓕.const.range κ → (∀ i, (P.1 * (M i).1).hull 𝓕.const.range (C * κ / δ) < C * κ) →
    HasNearIdentification 𝓕.const.range (δ * κ) δ (P.1 * X.1) Y.1 → (∀ i, base (X' i) = X * M i) → (∀ i, (X' i).HasDepth b) →
    ∃ Q X₀ Y₀ : η.Metric, base Q = P ∧ (∀ g : x.unif.group, (g • Q).Wide (θ * κ) (13 * ε)) ∧
      ∀ i, ∃ Y' : η.Metric, base Y' = Y * M i ∧ ∀ g : x.unif.group, Maps (13 * ε * (θ * κ)) (13 * ε) (g • Q * g • X' i) (g • Y') ∧
        |(g • Y').weight - (g • Y₀).weight - ((g • X' i).weight - (g • X₀).weight)| ≤ 16 * ε * (b + b) * x.unif.scale g := by
  obtain ⟨θ, θ0, langton⟩ := η.exists_lattice (ι := ι) n0
  refine ⟨θ, θ0, fun C c ε e => ?_⟩
  obtain ⟨δ, ⟨d, d'⟩, langton⟩ := langton C c ε e
  refine ⟨δ, ⟨d, d'⟩, fun P X Y M₀ X' κ b lev k b0 full small roof same depth => ?_⟩
  have rep (V : LocalActionSystems 𝒞 x) {S : Set Site} (s : S.Countable) : ∃ (N A : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ On T A ∧ V.1 = sys (𝓕.const N) A :=
    let ⟨N, A, _, T, t, d, n, a, _, h⟩ := (η.plain V).exists_off s; ⟨N, A, T, t, d, n, a, by simpa using h.base_eq⟩
  obtain ⟨N, A, S, s, -, n, a, hP⟩ := rep P Set.countable_empty
  obtain ⟨N₁, A₁, U, u, su, n₁, a₁, hX⟩ := rep X s
  rw [hP, hX, sys_mul_of_disjoint su (𝓕.const.on n) a (𝓕.const.on n₁) a₁, ← Hom.map_inf] at roof
  obtain ⟨N', A', R, hY, rk, le, few, into, fn, pre, im, gen⟩ := roof.exists_rel Y.good
  have good := hY ▸ Y.good
  have pos := rk ▸ (Sys.over_sys.1 good.finite.over).2.2
  obtain ⟨V, v, sv, uv, n', a', r⟩ : ∃ V : Set Site, V.Countable ∧ S ⊆ V ∧ U ⊆ V ∧ On V N' ∧ On V A' ∧ On V R :=
    let ⟨V, v, n', a', r⟩ := Site.exists_large ((eventually_on N').and ((eventually_on A').and (eventually_on R)))
    ⟨S ∪ U ∪ V, (s.union u).union v, fun _ h => .inl (.inl h), fun _ h => .inl (.inr h), On.inr n', On.inr a', On.inr r⟩
  choose M J T t vt m j hM using fun i => rep (M₀ i) v
  replace m i := On.mono (m i) (Set.subset_iUnion T i); replace j i := On.mono (j i) (Set.subset_iUnion T i)
  replace t := Set.countable_iUnion t; replace vt := Set.disjoint_iUnion_right.2 vt
  generalize ⋃ i, T i = T at *
  have pos' (i) := (Sys.over_sys.1 (hM i ▸ (M₀ i).good).finite.over).2.2
  have k' := mul_pos θ0 k
  obtain ⟨B, Q, lB, q, wide, langton⟩ := langton S T N A M J κ (1 + (b + b)) s t (vt.mono_left sv) n a m j (hP ▸ P.good) (hP ▸ lev) pos' k (hP ▸ full)
    fun i => hP ▸ hM i ▸ small i
  have bd : B ≲ ball 0 := q.comm.1.trans (by simp)
  obtain ⟨γ, tiny, γ0⟩ := ((eventually_all.2 fun i => eventually_le_nhds (a := 0) (b := ε * (θ * κ) * (exc (𝓕.const (N ⊓ N₁)) (A ⊔ A₁) * exc (𝓕.const (M i)) (J i)))
    (by have := pos' i; positivity)).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0)) |>.and self_mem_nhdsWithin).exists
  have oD : On V (R.relPreimage ⊤) := Class.relPreimage _ r (Class.top _)
  have lt := mul_lt_mul_of_pos_right (show δ < 4 * ε by linarith) pos
  obtain ⟨Λ₀, Γ, l₀, lΓ, le₀, few₀, comm, car⟩ := η.exists_carries (Λ := twist (-b) B ⊓ sub (η.old (R.relPreimage ⊤))) good into fn
    (pre.trans lt.le) (im.trans lt.le) (gen.trans_lt lt) ((twist_within_iff.2 bd).mono inf_le_left le_rfl)
    (by rw [Hom.map_inf, span_twist, q.span_eq, span_sub, inf_eq_right]; gcongr; exact le.trans inf_le_left) r n'
    (Class.inf _ (Lies.twist (Lies.mono lB sv) _) (lies_sub.2 (η.old.on oD))) γ0
  obtain ⟨X₀, x₀⟩ := exists_of (η := η) (Λ := twist (-b) (lat (η.old N₁))) (hX ▸ X.good) ⟨twist_within .., within_twist ..⟩
  obtain ⟨Y₀, y₀⟩ := exists_of good comm
  refine ⟨Q, X₀, Y₀, Subtype.ext (q.base_eq.trans hP.symm), fun g => ?_, fun i => ?_⟩
  · obtain ⟨_, _, _, q, w⟩ := wide g
    have := (g • Q).rank_pos
    exact ⟨_, _, _, q, fun Y l => (w Y l).trans (by gcongr; linarith)⟩
  have mV := On.compl (m i) vt; have jV := On.compl (j i) vt
  have off := su.union_left (vt.mono_left uv).symm
  obtain ⟨E, few, deep⟩ := langton i N₁ A₁ _ (On.compl n₁ off) (On.compl a₁ off) (On.compl oD vt.symm) le few
  have b₀ : base X₀ = X := Subtype.ext (x₀.base_eq.trans hX.symm)
  rw [← show base Y₀ = Y from Subtype.ext (y₀.base_eq.trans hY.symm)]
  exact car.exists_product q x₀ y₀ (hM i) (b₀ ▸ same i) (depth i) rk wide k' b0 e le le₀ (few₀.trans (tiny i)) few deep s su sv uv n a lB n₁ a₁ n' a' lΓ r l₀ mV jV

theorem hull_move_le (φ) (X : Sys 𝓕.Fn) (p : 0 ≤ c) : (𝓕.move φ X).hull 𝓕.const.range c ≤ X.hull 𝓕.const.range c := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  rw [push_sys, Sys.hull_sys, Sys.hull_sys, Emb.excess_hom_eq]
  refine div_le_div_of_nonneg_right (le_rawHull ?_) (exc_nonneg ..)
  rintro _ ⟨D, -, rfl⟩
  simpa only [← 𝓕.act_const, Emb.excess_hom_eq] using rawHull_le (N := 𝓕.act φ N) (A := 𝓕.act φ A) p (𝓕.const.range_self (σ φ.1.1 D))

theorem transport {X Y : η.Metric} {N X' : ι → η.Metric} {𝒵 : Set η.Metric} (l : InForwardCone (𝒞.V.cls (base Y).1 - 𝒞.V.cls (base X).1))
    (same : ∀ i, base (X' i) = base (X * N i)) (e : 0 < ε) (fin : 𝒵.Finite) :
    ∃ᶠ m : ℕ in atTop, ∃ (P : η.Metric) (w₀ : x.unif.group → ℝ), InForwardCone ((ε * m) • 𝒞.H - 𝒞.V.cls (base P).1) ∧ Unif.IsWeight w₀ ∧
      ∀ i, ∃ Y' : η.Metric, base Y' = base (P * (Y * N i) ^ m) ∧ ∀ g : x.unif.group,
        |(g • Y').weight - (g • (P * (Y * N i) ^ m)).weight - m * ((g • X' i).weight - (g • (X * N i)).weight) - w₀ g| ≤ ε * m * x.unif.scale g ∧
          ∀ V ∈ 𝒵, ((g • (X' i * V)) ^ m).Enters ε (g • (Y' * V ^ m)) := by
  have := fin.to_subtype
  obtain ⟨b, depth, b0⟩ := ((eventually_all.2 fun i => (X' i).eventually_hasDepth).and (eventually_gt_atTop 0)).exists
  obtain ⟨n, n0, C, c, pad⟩ := exists_pad (base X).good (base Y).good (fun i : ι ⊕ 𝒵 => (base (i.elim N (↑))).good) l e
  obtain ⟨θ, θ0, h⟩ := η.exists_carried ι n0
  obtain ⟨γ, γ0, times⟩ := exists_enters_mul η (div_pos c θ0) e
  obtain ⟨ε', e', lt⟩ := exists_between (lt_min (show 0 < γ / 13 by positivity) (show 0 < ε / (32 * b) by positivity))
  rw [lt_min_iff, lt_div_iff₀' (by simp), lt_div_iff₀ (by positivity)] at lt
  obtain ⟨δ, ⟨d, d'⟩, h⟩ := h C c ε' e'
  refine (pad δ d).mono fun m ⟨P, P', κ, k, p, lev, p', cls, full, small, roof⟩ => ?_
  let Q : LocalActionSystems 𝒞 x := ⟨P', p'⟩
  obtain ⟨B, X₀, Y₀, hB, wide, h⟩ := h ⟨P, p⟩ (base X ^ m) (Q * base Y ^ m) (fun i => base (N i) ^ m) (X' · ^ m) κ (m * b) lev k (by positivity) full
    (fun i => small (.inl i)) roof (by simp [same, mul_pow]) (depth · m)
  have u := (Y₀ * X ^ m).isWeight; have v := (X₀ * Y ^ m).isWeight
  obtain ⟨O, o, f⟩ := u.smooth; obtain ⟨O', o', f'⟩ := v.smooth
  refine ⟨η.plain Q, fun g => (g • (Y₀ * X ^ m)).weight - (g • (X₀ * Y ^ m)).weight, by rwa [base_plain],
    ⟨fun s g a b => by rw [u.left s g a b, v.left s g a b, mul_sub], O ⊓ O', o.inter o', fun g k m => congrArg₂ _ (f g k m.1) (f' g k m.2)⟩, fun i => ?_⟩
  obtain ⟨Y', eq, h⟩ := h i
  refine ⟨Y', by simp [eq, mul_pow, mul_assoc], fun g => ⟨?_, fun V mem => ?_⟩⟩
  · have := Unif.scale_pos g
    refine (congrArg _ ?_).trans_le ((h g).2.trans (by grw [← lt.2]; exact le_of_eq (by ring)))
    simp only [smul_mul', smul_pow', weight_mul, weight_pow, ← plain_smul, weight_plain]; ring
  obtain ⟨_, _, _, q, w⟩ := wide g
  obtain ⟨r, _, _, _, _, _, _, R, p₁, p₂, p₃, p₄⟩ := (h g).1
  have := (g • B).rank_pos; have := (g • B * g • X' i ^ m).rank_pos; have := lt.1.le
  rw [← smul_pow', mul_pow, smul_mul', smul_mul']
  refine times (g • B) _ _ _ (θ * κ) (C * κ / δ) (by positivity) ⟨_, _, _, q, fun Y l => (w Y l).trans (by gcongr)⟩
    ⟨r, _, _, _, _, _, _, R, p₁, p₂, p₃.trans (by gcongr), p₄.mono fun _ l => l.trans (by gcongr)⟩ ?_ ?_ <;> rw [show C / θ * (θ * κ) = C * κ by field_simp]
  · gcongr; linarith
  · rw [← smul_mul', base_smul, map_mul, map_pow, hB]
    exact (hull_move_le _ _ (by positivity)).trans_lt (small (.inr ⟨V, mem⟩))

end
end SteinbergRankThree.Frobenius.Valuation
