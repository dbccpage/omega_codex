import Gln.GaussianModel.MaassForms.Variety.StableHull.FrameFilter
import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankMonotonicity

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y K V Z : ∀ n, Sys (Ω n)} {N A A' B C : ∀ n, (Ω n).Sub Unit} {a b : ι → ℝ} {κ : I → ℝ} {c ε σ θ u Λ Λ' D : ℝ} {i : ι}

variable [DecidableEq ι] {s : Finset ι}
open Stable

theorem Stable.exists_eventually_backports_sys_mul (t : 𝓕.IsPad V κ a) (s) (e : 0 < ε) : ∃ δ > 0, ∀ Z, 𝓕.Rational Z → (∀ i ∈ s, 𝓕.deg Z i ≤ δ) →
    ∀ᶠ T : 𝓕.Pad in 𝓕.late s, CorankDominated 𝓕 V (fun n => κ n * ∏ i ∈ sᶜ, a i) (T.sys * Z) (T.unit s) ε := by
  obtain ⟨δ, d, h⟩ := exists_corankDominated 𝓕 e
  obtain ⟨η, p, le⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun i => small (mul_pos d (t.pos i)))).exists
  refine ⟨η, p, fun Z z k => ?_⟩
  filter_upwards [eventually_absorbed_sys_mul s (t.box.even.over.mul z.over), eventually_width_le_and_le_width (fun i _ => mul_pos d (t.pos i)) fun i => max (a i) (𝓕.deg Z i) / δ]
    with T ab w
  exact h s t T.isPad z (by rwa [mul_assoc]) (fun i m => ⟨w.1 i m, (k i m).trans (le i)⟩) fun i m => max_le_iff.1 ((div_le_iff₀' d).1 (w.2 i m))

theorem Stable.eventually_backports_sys (t : 𝓕.IsPad V κ a) (s) (e : 0 < ε) :
    ∀ᶠ T : 𝓕.Pad in 𝓕.late s, CorankDominated 𝓕 V (fun n => κ n * ∏ i ∈ sᶜ, a i) T.sys (T.unit s) ε := by
  obtain ⟨δ, d, h⟩ := exists_eventually_backports_sys_mul t s e
  simpa using h 1 .one (by simp [d.le])

theorem Pad.hullOver_le (T : 𝓕.Pad) (s) (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hullOver s X Λ ≤ 𝓕.hullIn (T.sys * X) (T.unit s) Λ :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun T : 𝓕.Pad => hullIn_nonneg (T.over.mul x) (T.unit_pos s) l⟩ T

theorem tendsto_hullOver (s) (x : 𝓕.Over X) (l : 0 ≤ Λ) :
    Tendsto (fun T : 𝓕.Pad => 𝓕.hullIn (T.sys * X) (T.unit s) Λ) (𝓕.late s) (𝓝 (𝓕.hullOver s X Λ)) := by
  have := nonempty_of_neBot (𝓕.late s)
  refine tendsto_order.2 ⟨fun c h => .of_forall fun T => h.trans_le (T.hullOver_le s x l), fun c h => ?_⟩
  obtain ⟨T, h⟩ := exists_lt_of_ciInf_lt h
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 h) Λ
  filter_upwards [eventually_backports_sys T.isPad s e] with S (k : CorankDominated 𝓕 _ (T.unit s) _ _ _)
  linear_combination k.hullIn_le x l + lt

theorem IsPad.hullOver_le (t : 𝓕.IsPad V κ a) (s) (x : 𝓕.Over X) (l : 0 ≤ Λ) :
    𝓕.hullOver s X Λ ≤ 𝓕.hullIn (V * X) (fun n => κ n * ∏ i ∈ sᶜ, a i) Λ :=
  Degree.le_of_small (fun ε => 𝓕.hullIn (V * X) (fun n => κ n * ∏ i ∈ sᶜ, a i) Λ + ε * Λ) fun _ e =>
    le_of_tendsto (tendsto_hullOver s x l) ((eventually_backports_sys t s e).mono fun _ h => h.hullIn_le x l)

theorem tendsto_curry_hullOver (s) {L : I → ℝ} (x : 𝓕.Over X) (p : ∀ᶠ n in 𝓕.𝒰, 0 ≤ L n) (t : Tendsto L 𝓕.𝒰 (𝓝 Λ)) :
    Tendsto (fun p : 𝓕.Pad × I => (p.1.sys p.2 * X p.2).hull (𝓕.const p.2) (L p.2 * p.1.unit s p.2) / p.1.unit s p.2)
      ((𝓕.late s).curry 𝓕.𝒰) (𝓝 (𝓕.hullOver s X Λ)) := fun U m => by
  refine ((tendsto_hullOver s x (ge_of_tendsto t p)).eventually (eventually_mem_nhds_iff.2 m)).mono fun T m => ?_
  exact tendsto_hullIn_of_tendsto (L := fun n => L n * T.unit s n) (T.over.mul x) (T.unit_pos s) (p.mono fun n p => mul_nonneg p (T.unit_pos s n).le)
    (t.congr fun n => (mul_div_cancel_right₀ _ (T.unit_pos s n).ne').symm) m

namespace Stable
variable {w : I → ℝ}

theorem Piece.tendsto_hullIn_hullOver (k : Piece 𝓕 K w σ) (s) (l : 0 ≤ Λ) :
    Tendsto (fun T : 𝓕.Pad => σ * 𝓕.hullIn (T.sys * K) (T.unit s) Λ) (𝓕.late s) (𝓝 (σ * 𝓕.hullOver s K Λ)) := by
  obtain z | x := Ultrafilter.eventually_or.1 k.alt
  · simp [tendsto_nhds_unique (k.share.congr' z) tendsto_const_nhds]
  · exact (tendsto_hullOver s x l).const_mul σ

omit [∀ n, Complete (Ω n)] in
theorem tendsto_term (s) (h : Tendsto w 𝓕.𝒰 (𝓝 σ)) : Tendsto (fun p : 𝓕.Pad × I => w p.2) ((𝓕.late s).curry 𝓕.𝒰) (𝓝 σ) :=
  fun _ m => Eventually.of_forall (f := 𝓕.late s) fun _ => h m

theorem Piece.tendsto_curry (k : Piece 𝓕 K w σ) (s) (l : 0 ≤ Λ) :
    Tendsto (fun p : 𝓕.Pad × I => w p.2 * ((p.1.sys p.2 * K p.2).hull (𝓕.const p.2) (Λ * p.1.unit s p.2) / p.1.unit s p.2))
      ((𝓕.late s).curry 𝓕.𝒰) (𝓝 (σ * 𝓕.hullOver s K Λ)) := fun _ m =>
  ((k.tendsto_hullIn_hullOver s l).eventually (eventually_mem_nhds_iff.2 m)).mono fun T m => k.tendsto T.over (T.unit_pos s) l m

end Stable

theorem IsPad.hullOver_le_sub (t : 𝓕.IsPad V κ a) (x : 𝓕.Over X) (l : 0 ≤ Λ)
    (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (V n * X n) ∧ (V n * X n).size - (K n).size ≤ c * (κ n * ∏ i ∈ sᶜ, a i) * (V n * X n).rank)
    (share : Tendsto (fun n => (K n).rank / (V n * X n).rank) 𝓕.𝒰 (𝓝 σ)) : 𝓕.hullOver s X Λ ≤ σ * 𝓕.hullOver s K Λ + c :=
  Degree.le_of_small (fun ε => σ * 𝓕.hullOver s K Λ + c + ε * Λ) fun _ e => le_of_tendsto_of_tendsto (tendsto_hullOver s x l)
    ((((piece_of_sub (t.box.even.over.mul x) (k.mono fun _ h => h.1) share).tendsto_hullIn_hullOver s l).add_const _).add_const _)
    ((eventually_backports_sys t s e).mono fun _ h => h.hullIn_le_sub x l k share)

theorem hullOver_mul_le (s) (x : 𝓕.Over X) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∃ δ > 0, ∀ Z, 𝓕.Rational Z → (∀ i ∈ s, 𝓕.deg Z i ≤ δ) → 𝓕.hullOver s (X * Z) Λ ≤ 𝓕.hullOver s X Λ + ε := by
  obtain ⟨T, h⟩ := ((tendsto_hullOver s x l).eventually_lt_const (lt_add_of_pos_right _ e)).exists
  obtain ⟨η, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 h) Λ
  refine (exists_eventually_backports_sys_mul T.isPad s e).imp fun δ => .imp_right fun h Z z d => ?_
  obtain ⟨S, (k : CorankDominated 𝓕 _ (T.unit s) _ _ _)⟩ := (h Z z d).exists
  have := k.hullIn_le x l
  rw [mul_assoc, mul_comm Z] at this
  linear_combination this + lt + S.hullOver_le s (x.mul z.over) l

omit [∀ n, Complete (Ω n)] in
theorem hullOver_congr (h : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.hullOver s X = 𝓕.hullOver s Y :=
  funext fun _ => iInf_congr fun _ => 𝓕.lim_congr (h.mono fun _ h => by simp [h])

theorem hullOver_nonneg (x : 𝓕.Over X) (l : 0 ≤ Λ) : 0 ≤ 𝓕.hullOver s X Λ :=
  ge_of_tendsto' (tendsto_hullOver s x l) fun T => hullIn_nonneg (T.over.mul x) (T.unit_pos s) l

theorem price_hullOver_le_of_nonneg (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hullOver s X Λ ≤ Λ :=
  le_of_tendsto' (tendsto_hullOver s x l) fun T => hullIn_le (T.over.mul x) (T.unit_pos s) l

theorem hullOver_zero (x : 𝓕.Over X) : 𝓕.hullOver s X 0 = 0 := (price_hullOver_le_of_nonneg x le_rfl).antisymm (hullOver_nonneg x le_rfl)

theorem hullOver_mono (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') : 𝓕.hullOver s X Λ ≤ 𝓕.hullOver s X Λ' :=
  le_of_tendsto_of_tendsto' (tendsto_hullOver s x l) (tendsto_hullOver s x (l.trans l')) fun T => hullIn_mono (T.over.mul x) (T.unit_pos s) l l'

theorem hullOver_le_add (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') : 𝓕.hullOver s X Λ' ≤ 𝓕.hullOver s X Λ + (Λ' - Λ) :=
  le_of_tendsto_of_tendsto' (tendsto_hullOver s x (l.trans l')) ((tendsto_hullOver s x l).add_const _)
    fun T => hullIn_le_add (T.over.mul x) (T.unit_pos s) l l'

theorem concaveOn_hullOver (x : 𝓕.Over X) : ConcaveOn ℝ (.Ici 0) (𝓕.hullOver s X) :=
  ⟨convex_Ici _, fun _ l _ l' p q p0 q0 e => le_of_tendsto_of_tendsto' (((tendsto_hullOver s x l).const_smul p).add ((tendsto_hullOver s x l').const_smul q))
    (tendsto_hullOver s x (convex_Ici _ l l' p0 q0 e)) fun T => (concaveOn_hullIn (T.over.mul x) (T.unit_pos s)).2 l l' p0 q0 e⟩

theorem continuousOn_hullOver (x : 𝓕.Over X) : ContinuousOn (𝓕.hullOver s X) (.Ici 0) :=
  LipschitzOnWith.continuousOn (K := 1) <| .of_le_add fun p l q l' => (le_total p q).elim
    (fun h => le_add_of_le_of_nonneg (hullOver_mono x l h) dist_nonneg) fun h => (hullOver_le_add x l' h).trans (by gcongr; exact le_abs_self _)

theorem Covers.hullOver_le (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (l : 0 ≤ Λ) : 𝓕.hullOver s Y Λ ≤ 𝓕.hullOver s X Λ :=
  le_of_tendsto_of_tendsto' (tendsto_hullOver s y l) (tendsto_hullOver s x l)
    fun T => (h.mul_left T.over).hullIn_le (T.over.mul x) (T.over.mul y) (T.unit_pos s) l

theorem hullOver_le_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) (l : 0 ≤ Λ) : 𝓕.hullOver s X Λ ≤ 𝓕.hullOver s (X * Y) Λ :=
  (covers_mul x y).hullOver_le (x.mul y) x l

theorem tendsto_hullOver_mul {α : Type*} {f : Filter α} {Z : α → ∀ n, Sys (Ω n)} (x : 𝓕.Over X) (z : ∀ᶠ j in f, 𝓕.Rational (Z j))
    (d : ∀ i ∈ s, Tendsto (fun j => 𝓕.deg (Z j) i) f (𝓝 0)) (l : 0 ≤ Λ) :
    Tendsto (fun j => 𝓕.hullOver s (X * Z j) Λ) f (𝓝 (𝓕.hullOver s X Λ)) := by
  refine tendsto_order.2 ⟨fun c h => z.mono fun j z => h.trans_le (hullOver_le_mul x z.over l), fun c h => ?_⟩
  obtain ⟨δ, p, k⟩ := hullOver_mul_le s x l (half_pos (sub_pos.2 h))
  filter_upwards [z, s.eventually_all.2 fun i m => (d i m).eventually_le_const p] with j z d
  linarith [k _ z d]

theorem hullOver_mul_eq (x : 𝓕.Over X) (z : 𝓕.Rational Z) (d : ∀ i ∈ s, 𝓕.deg Z i = 0) (l : 0 ≤ Λ) :
    𝓕.hullOver s (X * Z) Λ = 𝓕.hullOver s X Λ :=
  tendsto_const_nhds_iff.1 (tendsto_hullOver_mul (f := (⊤ : Filter Unit)) x (.of_forall fun _ => z) (by simpa) l)

theorem tendsto_hullOver_pad (s) (x : 𝓕.Over X) (l : 0 ≤ Λ) :
    Tendsto (fun T : 𝓕.Pad => 𝓕.hullOver s (T.sys * X) Λ) (𝓕.late s) (𝓝 (𝓕.hullOver s X Λ)) := by
  simp only [mul_comm _ X]
  exact tendsto_hullOver_mul x (.of_forall Pad.rational) (fun i m => (tendsto_width_free m).congr fun T => by rw [T.even.deg_eq]) l

end
end Maass.Varieties
