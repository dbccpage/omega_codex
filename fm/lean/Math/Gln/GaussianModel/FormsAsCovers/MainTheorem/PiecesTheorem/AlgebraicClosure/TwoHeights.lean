import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.CurveOverCurve
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.CurveHeight

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois Maass FormsAsCovers.Powers FormsAsCovers.Powers.Cover RankTwoForms.Slopes SteinbergRankThree.Constants Filter Topology
open Grand (Arith)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] (F : CoverField L) {x γ : ℝ}

def sight (b : Bool) : SitedFieldEmbedding F.Sq (ConstantUltralimit L) := cond b F.sight (F.sight.comp F.swap)

@[simp] theorem sight_leg (b) (A : F.lin.Sub ι) : sight F b (leg F b A) = stay L (F.incl A) := by cases b <;> simp [sight, leg]

theorem neutral_sight (b) (A : F.lin.Sub ι) : Neutral (sight F b (leg F (!b) A)) := by cases b <;> simpa [sight, leg] using F.neutral_frozen A

def squareConstsHeight (b : Bool) : Height F.sqConsts ⊤ :=
  ⟨ConstantUltralimit L, (sight F b).toPartialFieldEmb ⊤, le_top, by rintro _ _ _ ⟨C, -, rfl⟩; simpa using neutral_sight F b (F.const C)⟩

theorem forall_sqSizes {p : Height F.sqConsts ⊤ → Prop} : (∀ h ∈ F.sqSizes, p h) ↔ ∀ b, p (squareConstsHeight F b) := by
  rw [F.forall_sqSizes, Bool.forall_bool, and_comm]; rfl

theorem size_leg (b) {A : F.lin.Sub Unit} (l : rk A < 1) (bdl : Bdl (F.incl A)) (le : ht (F.incl A) ≤ 2 * x * (1 - rk A)) :
    F.sqSizes.Size (sys ⊤ (leg F b A)) (4 * x) := by
  have all : ∀ h ∈ F.sqSizes, Bdl (h.emb (leg F b A)) ∧ ht (h.emb (leg F b A)) ≤ ht (F.incl A) := (forall_sqSizes F).2 fun c => by
    change Bdl (sight F c _) ∧ ht (sight F c _) ≤ _
    obtain rfl | rfl := Bool.eq_or_eq_not b c
    · rw [sight_leg]; exact ⟨(stay L).bdl_iff.2 bdl, ((stay L).ht_eq bdl).le⟩
    · exact ⟨(neutral_sight F c A).1, (neutral_sight F c A).2.trans_le (ht_nonneg bdl)⟩
  have card : (F.sqSizes.card : ℝ) ≤ 2 := by classical exact_mod_cast (by unfold CoverField.sqSizes; convert Finset.card_le_two : F.sqSizes.card ≤ 2)
  refine (Grand.Count.Sizes.Size.of_ht (Sys.over_sys.2 ⟨Class.top _, trivial, by simpa using l⟩) fun h m => (all h m).1).mono ?_
  rw [excess_top_unit, Emb.rk_eq, div_le_iff₀ (sub_pos.2 l)]
  refine (Finset.sum_le_card_nsmul _ _ _ fun h m => (all h m).2).trans ?_
  rw [nsmul_eq_mul]; nlinarith [ht_nonneg bdl]

variable (Ω) in
structure Surface where
  k : SubField Ω
  σ : SitedFieldEmbedding F.Sq Ω
  generic : IsGeneric k σ
  gen : k ⊔ σ.range = ⊤

namespace Surface

def self : Surface F.Sq F := ⟨_, _, isGeneric_self F, top_unique fun _ _ X _ => SubField.sup_right ((SitedFieldEmbedding.id _).range_self X)⟩

variable {F} (S : Surface Ω F)

def curve (b : Bool) : Curve Ω F := ⟨_, _, S.generic.isLeg_sup b, (sup_legs ..).trans S.gen⟩

theorem le_curve (b) : S.k ≤ (S.curve b).k := le_sup_left

variable [IsCover F]

theorem exists_pad (b) (x0 : 0 < x) {p : Pad Ω → Prop} (h : ∀ᶠ P in (S.curve b).frames.pad x, p P) :
    ∃ P A, p P ∧ P.A = S.σ (leg F b A) ∧ Sized F (sys ⊤ (leg F b A)) (4 * x) ∧ ∃ B ∈ (coverSubfieldFamily F).set, sys ⊤ (leg F b B) = sys ⊤ (leg F b A) := by
  obtain ⟨P, ⟨bdl, le, B, mem, g, e⟩, m, q⟩ := (((coverSubfieldFamily F).frequently x0).and_eventually (((pads F).mem x).and (eventually_map.1 h))).exists
  have r : rk (perm g B) = rk P.A := by rw [← e, F.incl.rk_eq]
  have size : Sized F (sys ⊤ (leg F b (perm g B))) (4 * x) := fun γ k => by
    obtain ⟨A, (eq : γ (leg F b _) = leg F b A), h⟩ := k.leg b (perm g B)
    replace r : rk A = rk P.A := by rw [← r, ← (leg F b).rk_eq, ← eq, Emb.rk_eq, Emb.rk_eq]
    rw [e] at h
    simpa only [Grand.Count.sysMap_sys, eq, Lax.map_top] using size_leg F b (r.trans_lt P.rk_lt) (h bdl).1 ((h bdl).2.trans (by rwa [r]))
  exact ⟨_, perm g B, q, (Ext.pad_A _ m).trans (e ▸ (S.curve b).emb_incl _), size, B, mem,
    by simpa [SitedFieldEmbedding.map_perm] using (sys_perm g ⊤ (leg F b B)).symm⟩

theorem tilt_le (b) (x0 : 0 < x) (g : 0 < γ) (g1 : γ < 1) {Y : F.Sq.Sub Unit} (l : rk Y < 1) (small : tiltHt x (sight F b Y) ≤ γ ^ 2 * x * (1 - rk Y)) :
    (S.curve b).frames.tilt x x (S.σ Y) ≤ 28 * γ * x * (1 - rk Y) := by
  let C := (self F).curve b
  have ρ := sub_pos.2 l
  have low : C.k ≤ (leg F !b).range := sup_le (F.sqConst.range_le.2 fun _ _ C => ⟨F.const C, trivial, leg_const _ C⟩) le_rfl
  refine (C.tilt_map_le (S.curve b) S.σ (low.trans ((SitedFieldEmbedding.range_le _).2 fun _ _ A => SubField.sup_right ((S.σ.comp _).range_self A)))
    (fun _ => rfl) x0.le x0 Y).trans ?_
  let h : Height C.k ⊤ := ⟨ConstantUltralimit L, (sight F b).toPartialFieldEmb ⊤, le_top, fun x => by obtain ⟨A, -, rfl⟩ := low x; exact neutral_sight F b A⟩
  have good := C.pad_le_good h (fun {x η} x0 e => eventually_map.2 <| (((pads F).mem x).and ((isFrame (ground F) x).even e)).mono fun P ⟨m, ev⟩ => by
    obtain ⟨(B : L.Sub Unit), (bdl : Bdl B), -, (d : dist B (⊤ ⊓ P.A) ≤ η * exc (⊤ : L.Sub Unit) P.A), (ge : SlopesGe 0 ⊥ B (-η)), sum⟩ :=
      id (α := IsEven (⊤ : L.Sub Unit) P.A x η η) ev
    rw [Ext.pad_A _ m]
    change IsEven (L := ConstantUltralimit L) ⊤ (sight F b (leg F b (F.field.toLin P.A))) x η η
    rw [sight_leg, show F.incl _ = P.A from F.field.incl_toLin ((coverSubfieldFamily F).le m)]
    have s := HasFewerSections.of_keeps (keeps_stay L).slopes bdl
    refine ⟨stay L B, s.bdl, le_top, by simpa using d, (slopesGe_iff (subquotient_bot_of_bdl s.bdl)).2 (le_trans ?_ ((slopesGe_iff (subquotient_bot_of_bdl bdl)).1 ge)), ?_⟩
    · have a := h0_sub_h1 ⊥ B η; have b := h0_sub_h1 ⊥ (stay L B) η
      simp [s.ht_eq, rk_bot] at a b ⊢
      linarith [s.sub η]
    · have a := h0_sub_h1 B ⊤ (-x); have b := h0_sub_h1 (stay L B) ⊤ (-x)
      simp only [s.ht_eq, s.rk_eq, Degrees.ht_top, rk_top] at a b
      rw [excess_top_unit] at sum
      rw [excess_top_unit, Emb.rk_eq]
      linarith [s.quot (-x)]) x0
  obtain ⟨M, m, -, -, eq⟩ := exists_tiltHt x0.le (Class.top Neutral) (le_top (a := sight F b Y))
  have := C.frames.neBot x0
  have up := le_of_tendsto (C.frames.cost_tendsto_corank_add_tilt x0.le x0 Y)
    (good (good_upper (h := h) (M := M) x0 trivial m (add_pos x0 x0) g g1 (show 0 < γ * x * (1 - rk Y) by positivity)))
  change _ ≤ x * (1 - rk M) + ht M + (x + x) * (exc M (sight F b Y) / γ + 4 * γ * (1 - rk M + _)) + _ at up
  have d : dist M (sight F b Y) ≤ γ ^ 2 * (1 - rk Y) := le_of_mul_le_mul_left (by linarith [ht_nonneg m]) x0
  have e : exc M (sight F b Y) / γ ≤ γ * (1 - rk Y) := (div_le_iff₀ g).2 (by linarith [excess_le_dist₂ M (sight F b Y)])
  have r := (abs_le.1 (abs_rk_sub_le M (sight F b Y))).1
  rw [Emb.rk_eq] at r
  rw [Nat.card_unique, Nat.cast_one] at up
  have sq : γ ^ 2 ≤ 1 := by nlinarith
  linear_combination up + x * r + eq + small + γ * x * (1 - rk Y) * g1 + 2 * x * e + 8 * x * γ * (r + d + (1 - rk Y) * sq)

end Surface

variable {F} {k : SubField Ω} {σ : SitedFieldEmbedding F.Sq Ω}

def IsGeneric.surface (h : IsGeneric k σ) : Surface (k ⊔ σ.range).lin F := by
  let E := k ⊔ σ.range
  let τ := σ.codRestrict E fun _ _ A => SubField.sup_right (σ.range_self A)
  have e {ι : Type} [Finite ι] (A : F.Sq.Sub ι) : E.incl (τ A) = σ A := SitedFieldEmbedding.incl_codRestrict ..
  have old : E ≤ old k := sup_le le_baseConstantPart (range_le_of_legs fun b _ _ A => (h.isLeg b).sup_range_le (SubField.sup_right ((σ.comp _).range_self A)))
  have le : E ≤ (k.preimage E.incl ⊔ τ.range).image E.incl := sup_le (fun _ _ X x => by
    obtain ⟨X, rfl⟩ := E.exists_incl (SubField.sup_left x); exact ⟨X, SubField.sup_left x, rfl⟩)
    (σ.range_le.2 fun _ _ A => ⟨_, SubField.sup_right (τ.range_self A), e A⟩)
  exact ⟨k.preimage E.incl, τ, ⟨(plenty le_sup_left h.rich.packings (h.rich.swaps_iff_le_exchangeable.2 old)).rich, fun C => (congrArg (k ·) (e _)).mpr (h.const C),
    fun s t A X x => by rw [← E.incl.rk_eq, ← E.incl.rk_eq (τ A ⊓ X), Hom.map_inf, Hom.map_inf, e, e]; exact h.rk_eq s t A x⟩,
    top_unique fun _ _ X _ => (SubField.preimage_image E.incl).le (le (E.incl_mem X))⟩

@[simp] theorem IsGeneric.incl_surface (h : IsGeneric k σ) (A : F.Sq.Sub ι) : (k ⊔ σ.range).incl (h.surface.σ A) = σ A :=
  SitedFieldEmbedding.incl_codRestrict σ (fun _ _ A => SubField.sup_right (σ.range_self A)) A

end FormsAsCovers.Summit.Closed
