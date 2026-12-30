import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.GeneratingVector
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Kernels

namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
variable {K F E F' ι : Type} [OpField K] [OpField F] [OpField E] [OpField F'] [Consts K F] {ε δ ν r : ℝ} {d : ℕ} {ω : ℕ → ℝ} {τ : ℚ} {j : ℕ → ℕ}

theorem exists_even {T : Set Site} (c : T.Countable) : ∃ g : 𝔖, ∀ {R : Type} [OpField R] (a : R), (Lies T a → g • ev a = a) ∧ Lies Tᶜ (g • od a) := by
  obtain ⟨g, e⟩ := Site.exists_extend c even.injective.injOn
  refine ⟨g⁻¹, fun a => ⟨fun l => inv_smul_eq_iff.2 (move_eq _ l e), ((lies_move odd (Nominal.lies a)).image g⁻¹).mono ?_⟩⟩
  rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩ m
  exact even_ne_odd _ s ((e _ m).symm.trans (by simp))

theorem apart_of_lies {T : Set Site} {a : E} {b : F} (h : Lies (even '' univ ∪ odd '' T) a) (k : Lies Tᶜ b) : a ⫫ od b :=
  h.apart (lies_move _ k) (disjoint_union_left.2 ⟨disjoint_halves.mono (image_subset_range ..) (image_subset_range ..),
    disjoint_image_of_injective odd.injective disjoint_compl_right⟩)

theorem eventually_errors {α : Type} {l : Filter α} [CountableInterFilter l] {p : ℝ → α → Prop} (h : ∀ ε > 0, ∀ᶠ j in l, p ε j)
    (mono : ∀ ε δ j, 0 < ε → ε ≤ δ → p ε j → p δ j) : ∀ᶠ j in l, ∀ ε > 0, p ε j :=
  (eventually_countable_forall.2 fun n : ℕ => h (1 / (n + 1)) (by positivity)).mono fun _ k _ z =>
    let ⟨n, l⟩ := exists_nat_one_div_lt z; mono _ _ _ (by positivity) l.le (k n)

namespace IsFrame
variable {A B : ℕ → Set F} {P : ℕ → F} {e : ℕ → K}

theorem copy (h : IsFrame ω r A P e) (g : 𝔖) : IsFrame ω r ((g • ·) '' A ·) (g • P ·) (g • e ·) :=
  ⟨fun m => by rw [← smul_mul', h.idem], fun m => by rw [map_smul, ← smul_mul', h.fix], by rw [← UltraPower.smul_mk, rank_smul, h.rank], by simpa using h.share,
    h.le.imp fun _ _ _ h => image_singleton ▸ h.copy g, h.ge.imp fun _ _ _ h => image_singleton ▸ h.copy g⟩

theorem like {A B : ι → ℕ → Set F} {P : ι → ℕ → F} {e : ι → ℕ → K} {r : ι → ℝ} {S : Set ι} (h : ∀ t ∈ S, IsFrame ω (r t) (A t) (P t) (e t))
    (k : ∀ᶠ m in late, Like K 0 0 (A · m) (B · m)) : ∃ θ : ℕ → Fˣ, ∀ t ∈ S, IsFrame ω (r t) (B t) (fun m => θ m * P t m) (e t) := by
  obtain ⟨θ, k⟩ := k.choice
  refine ⟨θ, fun t i => ⟨(h t i).idem, fun m => by rw [mul_assoc, (h t i).fix], (h t i).rank, (h t i).share.mono fun _ => (rank_mul_le_right ..).trans,
    fun η p => k.mp <| ((h t i).le η p).mono fun m h k => ?_, fun η p => k.mp <| ((h t i).ge η p).mono fun m h k => ?_⟩⟩
  · simpa only [image_singleton, add_zero] using (h.lmul (θ m)).trans (k t).1
  · simpa only [image_singleton, zero_add] using (k t).2.trans (h.lmul (θ m))

end IsFrame

variable {X : Tower K F late Unit d} {A : ℚ → ℕ → Set F} {P P' : ℚ → ℕ → F} {e e' : ℚ → ℕ → K}

theorem Extends.mono {T w B} (h : Extends X ν ε T w B) (p : 0 < ν) (l : ε ≤ δ) : Extends X ν δ T w B :=
  have := X.v_pos; Eventually.mono h fun _ => .imp fun _ => .imp_right fun h => h.weaken (by gcongr) l

variable (X) in
def EventuallyExtends (ν : ℝ) (ω : ℕ → ℝ) (A : ℚ → ℕ → Set F) : Prop := ∀ T, ∀ ε > 0, ∀ᶠ m in late, Extends X ν ε T (ω m) (A · m)

variable [Serves K F]

theorem EventuallyExtends.transfer (h : EventuallyExtends X ν ω A) (pν : 0 < ν) (frames : ∀ t ≤ τ, IsFrame ω (ν * max (t : ℝ) 0 ^ d) (A t) (P t) (e t)) {S : Set Site} (count : S.Countable) :
    ∀ᶠ j in fast, ∃ u θ : ℕ → F, Lies Sᶜ u ∧ (∀ t m, P t m ⫫ u m) ∧ (∀ᶠ m in late, ‖u m‖ * ω m ≤ level X ν j m) ∧
      Frames X ν τ j (fun t m => θ m * (u m * P t m)) e := by
  classical
  have v := X.v_pos
  obtain ⟨S', count', lies⟩ := exists_lies P
  obtain ⟨g, hg⟩ := exists_even (count.union count')
  let Q (ε : ℝ) (t : Iic τ) (m i : ℕ) (x : lying F (S ∪ S')ᶜ × F) := ‖x.1.1‖ * ω m ≤ ν / X.v / X.κ i ∧
    Close K (ε * (ν / X.v / X.κ i)) ε {x.2 * (x.1.1 * P t m)} (cut K (ν / X.v / X.κ i) (X.pad (fun _ => t) i)) ∧
    Close K (ε * (ν / X.v / X.κ i)) ε (cut K (ν / X.v / X.κ i) (X.pad (fun _ => t) i)) {x.2 * (x.1.1 * P t m)}
  have mono {ε δ t m i x} (l : ε ≤ δ) (h : Q ε t m i x) : Q δ t m i x := ⟨h.1, h.2.1.weaken (by gcongr) l, h.2.2.weaken (by gcongr) l⟩
  have main (T : Finset (Iic τ)) (ε) (p : 0 < ε) : ∀ᶠ m in late, ∀ᶠ i in late, ∃ x, ∀ t ∈ T, Q ε t m i x := by
    filter_upwards [h (T.image Subtype.val) _ (half_pos p),
      T.eventually_all.2 fun t _ => ((frames t t.2).le _ (half_pos p)).and ((frames t t.2).ge _ (half_pos p))] with m h near
    refine Eventually.mono h fun i ⟨u, l, θ, like⟩ => ?_
    have tensor {A B : Set F} (h : Close K (ε / 2 * ω m) (0 + ε / 2) A B) : Close K (ε / 2 * (ν / X.v / X.κ i)) (ε / 2) (tens A {u}) (tens B {u}) :=
      (close_tens (a := 1) (b := u) h (close_single u) (by simp) (by simp)).weaken (by nlinarith) (by simp)
    obtain ⟨θ, k⟩ := ((Like.copy (K := K) (A := fun t : T => tens {P t m} {u}) (B := fun t => {g • od u * P t m})
      (fun _ => finite_tens (finite_singleton _) (finite_singleton _)) g fun t => by
        rw [tens_pair, image_singleton, commute_evenEmbedding_oddEmbedding, smul_mul', (hg _).1 (((lies.apply _).apply m).mono subset_union_right)]).symm.trans
      (.of_close fun t : T => (near t t.2).imp tensor tensor)).trans ⟨θ, fun t : T => like ⟨t, Finset.mem_image_of_mem _ t.2⟩⟩
    simp only [image_singleton] at k
    exact ⟨(⟨_, (hg u).2⟩, θ), fun t m => ⟨by simpa only [rank_smul, norm_hom] using l, (k ⟨t, m⟩).1.weaken (by linarith) (by linarith),
      (k ⟨t, m⟩).2.weaken (by linarith) (by linarith)⟩⟩
  filter_upwards [eventually_countable_forall.2 fun T => eventually_fast (main T) fun _ _ _ _ l => .imp fun _ h t m => mono l (h t m)] with j k
  obtain ⟨x, k⟩ := exists_choices (P := fun ε t m => Q ε t m (j m)) (fun _ _ _ _ _ => mono) fun ε p T fin => by simpa only [fin.mem_toFinset] using k fin.toFinset ε p
  have apart (t m) : P t m ⫫ (x m).1.1 := ⟨_, ((lies.apply _).apply m).mono subset_union_right, (x m).1.2⟩
  have small := (k 1 one_pos ⊤).mono fun _ => And.left
  refine ⟨(x · |>.1), (x · |>.2), lies_pi.2 fun m => Lies.mono (x m).1.2 (by simp), apart, small, fun t l => ⟨(frames t l).idem,
    fun m => by simp only [mul_assoc, (frames t l).fix], (frames t l).rank, small.mp <| (frames t l).share.mono fun m a b => ?_,
    fun η p => (k η p ⟨t, l⟩).mono fun _ h => h.2.1.weaken le_rfl (by simp), fun η p => (k η p ⟨t, l⟩).mono fun _ h => h.2.2.weaken le_rfl (by simp)⟩⟩
  exact (rank_mul_le_right ..).trans (by rw [(apart t m).symm.rank_mul]; exact le_trans (by gcongr) b)

variable [NeZero d]

theorem eventually_fine (X : Tower K F late Unit d) (pν : 0 < ν) : ∀ᶠ j in fast, Fine (level X ν j) :=
  eventually_fast (p := fun ε _ j => 0 < ν / X.v / X.κ j ∧ ν / X.v / X.κ j ≤ ε) (fun _ p => .of_forall fun _ =>
    (((Dense.tendsto_unit X).const_div_atTop _).eventually_le_const p).mono fun j l => ⟨div_pos (div_pos pν X.v_pos) (Nat.cast_pos.2 (X.κ_pos j)), l⟩)
    fun _ _ _ _ l h => ⟨h.1, h.2.trans l⟩

theorem eventually_of_tower_sequence {X' : ℕ → Tower K F late Unit d} (h : ∀ m, X.Above (X' m)) (pν : 0 < ν) : ∀ᶠ j in fast, ∀ (ω : ℕ → ℝ) (q : ℕ → K),
    (∀ m, ω m = level (X' m) ν j m) → (∀ᶠ m in late, ‖q m‖ = ω m) → EventuallyExtends X ν ω fun t m => tens ((X' m).pad (fun _ => t) (j m)) {emb K F (q m)} := by
  filter_upwards [eventually_countable_forall.2 fun T => eventually_fast (fun ε p => .of_forall fun m => eventually_extends (h m) pν T p)
    fun _ _ _ _ l h q e => (h q e).mono pν l] with j k ω q e rank T ε p
  exact rank.mp <| (k T ε p).mono fun m k rank => rank ▸ k _ (rank.trans (e m))

omit [Serves K F] [NeZero d] in
theorem eventually_wide [Consts E F'] {A B : ℕ → ℕ → Set F'} (pν : 0 < ν) (h : ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late, Close E ε (X.κ i * (r + ε)) (A m i) (B m i)) :
    ∀ᶠ j in fast, Wide E (level X ν j) (ν / X.v * r) (fun m => A m (j m)) fun m => B m (j m) := by
  have v := X.v_pos
  filter_upwards [eventually_fast h fun _ _ _ _ l h => h.wider l] with j k η p
  refine (k (min η (η / (ν / X.v))) (by positivity)).mono fun m k => k.weaken (min_le_left ..) ?_
  grw [min_le_right]; exact le_of_eq (by unfold level; field_simp)

variable (X) in
omit [Serves K F] in
theorem eventually_long (B : Base K F E F') (pν : 0 < ν) (t : ℚ) : ∀ᶠ j in fast, ∀ r, (letI : Consts E F' := ⟨B.x⟩
    Wide E (level X ν j) r (fun m => B.y '' X.pad (fun _ => t) (j m)) fun _ => ∅) → ν * max (t : ℝ) 0 ^ d ≤ r := by
  let _ : Consts E F' := ⟨B.x⟩
  have v := X.v_pos
  have κ (i) : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)
  have pos (j m) : 0 < level X ν j m := div_pos (div_pos pν v) (κ _)
  obtain l | z := le_or_gt (t : ℝ) 0
  · refine .of_forall fun j r h => le_of_forall_pos_le_add fun η p => (h η p).exists.elim fun m h => ?_
    simpa [l, NeZero.ne] using (le_div_iff₀ (pos ..)).1 h.1
  have s := X.stable (t := fun _ => t) fun _ => Rat.cast_pos.1 z
  rw [monomial, Fintype.prod_unique] at s
  filter_upwards [eventually_fast (fun ε p => .of_forall fun _ => stable_lower s (by positivity) le_rfl (sub_lt_self 1 p)) fun _ _ _ _ l h => le_trans (by linarith) h] with j k r h
  rw [max_eq_left z.le, ← one_le_div (by positivity)]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun η => (r + η) / (ν * t ^ d) + η + η)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun η p => ?_)
  obtain ⟨m, k, h⟩ := ((k η p).and (h η p)).exists
  have := (h.weaken le_rfl (r' := X.κ (j m) * (X.v * t ^ d) * ((r + η) / (ν * t ^ d))) (le_of_eq (by unfold level; field_simp))).excess
    (div_nonneg (by simpa using (le_div_iff₀ (pos ..)).1 h.1) (by positivity))
  linarith [k.trans ((B.le _ (X.finite ..) _ (mul_pos (κ _) (by positivity))).trans this)]

variable (X) in
theorem eventually_frames (pν : 0 < ν) (pτ : 0 ≤ τ) (small : ν * τ ^ d < 1) : ∀ᶠ j in fast, ∃ P e, Frames X ν τ j P e := by
  have dim (t : ℚ) (ε) (p : 0 < ε) : ∀ᶠ _ : ℕ in late, ∀ᶠ i in late, Close K ε (X.κ i * (X.len (real fun _ => t) + ε)) (X.pad (fun _ => t) i) ∅ :=
    (eventually_pair_iff_eventually_eventually.1 (stable_close (X.stable_real (real fun _ => t)) (X.len_nonneg _) p)).mono fun _ h => h.mono fun _ h =>
      (Close.move_iff odd (X.finite ..)).1 (by simpa using! h)
  filter_upwards [eventually_fine X pν, eventually_countable_forall.2 fun t => (eventually_wide pν (dim t)).and (eventually_long X (.self K F) pν t)] with j fine h
  choose! P e k using fun t (l : t ≤ τ) => exists_isFrame (K := K) (r := ν * max (t : ℝ) 0 ^ d) fine (fun m => X.finite (fun _ => t) (j m))
    (lt_of_le_of_lt (by gcongr; exact_mod_cast max_le l pτ) small) ⟨by convert! (h t).1 using 1; simp [Tower.len, real, ← mul_assoc, X.v_pos.ne'], fun r k => (h t).2 r (by simpa only [OpHom.id_apply, image_id', show ⇑(OpHom.id F) = fun s => s from rfl] using! k)⟩
  exact ⟨P, e, k⟩

variable (X) in
structure Good (B : Base K F E F') (ν : ℝ) (j : ℕ → ℕ) : Prop where
  pos : 0 < ν
  fine : Fine (level X ν j)
  isLate : EventuallyExtends X ν (level X ν j) fun t m => cut K (level X ν j m) (X.pad (fun _ => t) (j m))
  embeds {τ P e t} : Frames X ν τ j P e → t ≤ τ → Embeds B.x (level X ν j) (B.y <| P t ·) (B.k <| e t ·)

variable (X) in
theorem eventually_good (B : Base K F E F') (pν : 0 < ν) : ∀ᶠ j in fast, Good X B ν j := by
  filter_upwards [eventually_fine X pν, eventually_of_tower_sequence (fun _ => X.above_self) pν, eventually_countable_forall.2 (eventually_long X B pν)] with j fine late long
  refine ⟨pν, fine, late _ _ (fun _ => rfl) fine.rank, fun h l => ?_⟩
  let _ : Consts E F' := ⟨B.x⟩; let _ : Consts K E := ⟨B.k⟩; let _ : Consts K F' := ⟨B.x.comp B.k⟩
  have := (h _ l).hom B.y B.comm
  simp only [cut, image_tens, image_singleton, B.comm] at this
  exact IsFrame.embeds (K := K) (E := E) (fun _ => rfl) fine this (fun _ => (X.finite ..).image _) (long _)

variable (X) in
def Keeps (B : Base K F E F') (f : UltraPower F' late) (a b : ℚ) : Prop := ∀ z, .mk late z = f → ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ j in late,
  letI : Consts E F' := ⟨B.x⟩; Close E ε (X.κ j * (0 + ε)) (tens {z m} (B.y '' X.pad (fun _ => a) j)) (od '' (B.y '' X.pad (fun _ => b) j))

abbrev Base.Carries (B : Base K F E F') (ω : ℕ → ℝ) (P : ℚ → ℕ → F) (e : ℚ → ℕ → K) (a b : ℚ) :=
  Models.Carries B.x ω (B.y <| P a ·) (B.y <| P b ·) (B.k <| e b ·)

theorem Keeps.eventually {B : Base K F E F'} {f a b} (h : Keeps X B f a b) (pν : 0 < ν) :
    ∀ᶠ j in fast, ∀ ⦃τ P e⦄, Frames X ν τ j P e → a ≤ τ → b ≤ τ → ∃ ζ, B.Carries (level X ν j) P e a b f ζ := by
  let _ : Consts E F' := ⟨B.x⟩; let _ : Consts K E := ⟨B.k⟩; let _ : Consts K F' := ⟨B.x.comp B.k⟩
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late f
  filter_upwards [eventually_fine X pν, eventually_wide pν (h z rfl)] with j fine h τ P e k la lb
  replace k (t l) := (k t l).hom B.y B.comm
  simp only [cut, image_tens, image_singleton, B.comm, mul_zero] at k h
  exact h.exists_carries (K := K) (fun _ => rfl) fine (k a la) (k b lb)

end FormsAsCovers.Blur.ModuleRanks.Models
