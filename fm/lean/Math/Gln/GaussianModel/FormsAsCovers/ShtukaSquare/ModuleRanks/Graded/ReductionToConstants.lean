import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.SheafRelations
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.DirectImages

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {Ω Λ W κ : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] [Fintype κ]

def relationSites : Site ↪ Site := odd.trans spare

theorem relationSites_subset : (Set.range spare)ᶜ ⊆ (Set.range relationSites)ᶜ := Set.compl_subset_compl.2 (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)

theorem exists_berth : ∃ χ : Site ↪ Site, (∀ s, χ (even (relationSites s)) = odd s) ∧ ∀ s, (∀ t, even (relationSites t) ≠ s) → χ s = even s := by
  obtain ⟨g, a, -, b⟩ := FormsAsCovers.Blur.True.exists_swap (relationSites.trans (even.trans even)) odd (by simp)
  exact ⟨even.trans g.toEmbedding, a, fun s h => b _ (by simpa) (by simp)⟩

def berth : Site ↪ Site := exists_berth.choose

theorem berth_relationSites (s) : berth (even (relationSites s)) = odd s := exists_berth.choose_spec.1 s
theorem berth_eq {s} (h : ∀ t, even (relationSites t) ≠ s) : berth s = even s := exists_berth.choose_spec.2 s h

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 1600000

variable (Q mem) in
structure Stage (ν : Bool → ℝ) (τ : Bool → ℚ) where
  𝓢 : Graded (ℚ × ℚ) (𝕊).R
  Φ : Bool → ℚ × ℚ → ℚ × ℚ → (𝕊).R → M.X.Lim
  𝓡 : Graded ℚ M.X.Lim
  π : Bool → ℚ → ℚ → M.X.Lim → consts M.X.Lim
  count : 𝓢.all.Countable
  direct (y : Bool) : IsDirect Q mem y (ν y) (τ y) 𝓢 (Φ y)
  model (y : Bool) : IsModel M.X (ν !y) (τ !y) 𝓡 (π y)
  full : HasConsts 𝓡
  maps (y : Bool) {a b : ℚ × ℚ} {f : (𝕊).R} : f ∈ 𝓢.sec (b - a) → Φ y a b f ∈ 𝓡.sec (second y b - second y a)

variable {ν : Bool → ℝ} {τ : Bool → ℚ}

variable (Q mem ν τ) in
def stages : Filter (Stage Q mem ν τ) := (𝕊).graded.large.bind fun 𝓢 => ⨆ Φ : {Φ : Bool → _ // ∀ y, IsDirect Q mem y (ν y) (τ y) 𝓢 (Φ y)},
  (sections M.X.Lim).large.bind fun 𝓡 => 𝓟 {s | s.𝓢 = 𝓢 ∧ s.Φ = Φ.1 ∧ s.𝓡 = 𝓡}

theorem eventually_stages {P : Stage Q mem ν τ → Prop} : (∀ᶠ s in stages Q mem ν τ, P s) ↔ ∀ᶠ 𝓢 in (𝕊).graded.large, ∀ Φ : Bool → _, (∀ y, IsDirect Q mem y (ν y) (τ y) 𝓢 (Φ y)) →
    ∀ᶠ 𝓡 in (sections M.X.Lim).large, ∀ s : Stage Q mem ν τ, s.𝓢 = 𝓢 → s.Φ = Φ → s.𝓡 = 𝓡 → P s := by
  simp only [stages, eventually_bind, eventually_iSup, eventually_principal, Subtype.forall, Set.mem_ofPred_eq, and_imp]

theorem stages_square {P : _ → Prop} (h : ∀ᶠ 𝓢 in (𝕊).graded.large, P 𝓢) : ∀ᶠ s in stages Q mem ν τ, P s.𝓢 :=
  eventually_stages.2 (h.mono fun _ h _ _ => .of_forall fun _ _ e _ _ => e ▸ h)

theorem stages_factor {P : _ → Prop} (h : ∀ᶠ 𝓡 in (sections M.X.Lim).large, P 𝓡) : ∀ᶠ s in stages Q mem ν τ, P s.𝓡 :=
  eventually_stages.2 (.of_forall fun _ _ _ => h.mono fun _ h _ _ _ e => e ▸ h)

theorem stages_mem {D f} (m : f ∈ (𝕊).graded.sec D) : ∀ᶠ s in stages Q mem ν τ, f ∈ s.𝓢.sec D := stages_square (P := (f ∈ ·.sec D)) (Graded.eventually_mem m)

theorem stages_mem₁ {D : ℚ} {f} (m : f ∈ Blur.sec M.X.Lim D) : ∀ᶠ s in stages Q mem ν τ, f ∈ s.𝓡.sec D :=
  stages_factor (P := (f ∈ ·.sec D)) (Graded.eventually_mem (𝓐 := sections M.X.Lim) m)

theorem exists_stage {𝓢 Φ 𝓡 π} (h : IsDirect Q mem true (ν true) (τ true) 𝓢 Φ) (k : IsModel M.X (ν false) (τ false) 𝓡 π) {P : Stage Q mem ν τ → Prop}
    (large : ∀ᶠ s in stages Q mem ν τ, P s) :
    ∃ s, P s ∧ (∀ a b, ∀ f ∈ 𝓢.sec (b - a), s.Φ true a b f = Φ a b f) ∧ ∀ a b, ∀ f ∈ 𝓡.sec (b - a), s.π true a b f = π a b f := by
  obtain ⟨F, sub, count, large⟩ := Graded.eventually_large.1 (eventually_stages.1 large)
  obtain ⟨Φ₁, h₁, same⟩ := h.extend sub count
  obtain ⟨Φ₂, h₂, -⟩ := k.exists_direct false sub count
  have direct (y) : IsDirect Q mem y (ν y) (τ y) (.closure F) (cond y Φ₁ Φ₂) := by
    cases y; exacts [h₂.mono (Graded.closure_mono fun _ m => .inl (.inr m)), h₁.mono (Graded.closure_mono fun _ m => .inl (.inr m))]
  replace count := Graded.countable_closure count
  obtain ⟨E, sub, count', large⟩ := Graded.eventually_large.1 <| (large _ Graded.subset_closure _ direct).and <| eventually_all.2 fun y => eventually_countable_forall.2 fun b =>
    (eventually_countable_ball count).2 fun p m => Graded.eventually_mem ((direct y).mem_sec (Graded.mem_sub m b))
  obtain ⟨π₁, k₁, same'⟩ := k.extend sub count'
  obtain ⟨π₀, k₀, -⟩ := h.exists_model (𝓡 := .closure ∅) (Graded.closure_le.2 (Set.empty_subset _)) (Set.image_subset_iff.2 fun p m =>
    (Graded.mem_of_le ((Graded.closure_le (𝓡 := 𝓢.comap (.inl ℚ ℚ) (𝕊).fst.toRingHom)).2 (Set.empty_subset _)) (a := p.1) (s := p.2) m :))
  obtain ⟨π₂, k₂, -⟩ := k₀.extend sub count'
  obtain ⟨good, maps⟩ := large _ subset_generatedRing
  exact ⟨⟨_, (cond · Φ₁ Φ₂), generatedRing E, (cond · π₁ π₂), count, direct, Bool.rec (k₂.mono (generatedRing_mono Set.subset_union_right)) (k₁.mono (generatedRing_mono Set.subset_union_right)),
    fun _ => const_mem_generatedRing, fun y a b f m => by simpa only [sub_sub_cancel] using maps y b (b - a, f) m⟩, good _ rfl rfl rfl, same, same'⟩

theorem graded_move (J) {D f} (m : f ∈ (𝕊).graded.sec D) : moveHom J f ∈ (𝕊).graded.sec D := move_mem' (S := 𝕊) (D := deg D) J m

namespace Stage
variable (s : Stage Q mem ν τ) (const : consts M.X.Lim →+* Module.End Λ W) {a b D E : ℚ × ℚ} {f : (Q.square mem).R} {A B : Set ((ℚ × ℚ) × (Q.square mem).R)} {G : Gauge Λ}

theorem isMaps (y) : s.𝓢.Maps s.𝓡 (second y) (s.Φ y) := ⟨(s.direct y).isRep, s.maps y⟩

def flat (y : Bool) (a b : ℚ × ℚ) (f : (𝕊).R) : consts M.X.Lim := s.π y (second y a) (second y b) (moveHom berth (s.Φ y a b f))

theorem isRep (y) : IsRep s.𝓢 (s.flat y) := ((s.model y).isRep.comp (Graded.maps_hom (𝓢 := s.𝓡) (p := id) (moveHom berth) (s.full.move berth))).comp (s.isMaps y)

theorem flat_off (y) (m : f ∈ s.𝓢.sec (b - a)) (l : Lies (Set.range relationSites)ᶜ f) : s.flat y a b f = s.π y (second y a) (second y b) (ev (s.Φ y a b f)) := by
  obtain ⟨T, -, lies⟩ := (s.direct y).lies
  obtain ⟨Z, sub, count, k⟩ := (lies m l).exists_countable
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend count even.injective.injOn
  refine congrArg (s.π y _ _) ((move_eq berth k fun u x => (e u x).trans (berth_eq ?_).symm).trans (move_eq even k e).symm)
  obtain ⟨v, n, rfl⟩ | ⟨v, -, rfl⟩ := sub x
  exacts [by simpa using n, by simp]

theorem flat_other (y) {x : M.X.Lim} (m : (𝕊).side (!y) x ∈ s.𝓢.sec (b - a)) (k : x ∈ s.𝓡.sec (second y b - second y a)) (e : first y a = first y b) :
    s.flat y a b ((𝕊).side (!y) x) = s.flat y b b 1 * s.π y (second y a) (second y b) (moveHom berth (ev x)) := by
  rw [flat, flat, ← (s.model y).isRep.mul (s.full.move _ (s.maps y (s.𝓢.one_mem' b))) (s.full.move berth (s := ev x) (s.full.move even k)), ← map_mul, (s.direct y).other m e,
    (s.direct y).shift (s.𝓢.one_mem' a) (s.𝓢.one_mem' b) e e]
  obtain ⟨c, -, e⟩ := (s.direct y).one_eq b
  rw [e, (Variety.commute_evenEmbedding_oddEmbedding ..).eq]

theorem flat_relationSites (y) {x : M.X.Lim} (m : moveHom relationSites ((𝕊).side (!y) x) ∈ s.𝓢.sec (b - a)) (k : x ∈ s.𝓡.sec (second y b - second y a)) (e : first y a = first y b) :
    s.flat y a b (moveHom relationSites ((𝕊).side (!y) x)) = s.flat y b b 1 * s.π y (second y a) (second y b) (od x) := by
  rw [show moveHom relationSites ((𝕊).side (!y) x) = (𝕊).side (!y) (moveHom relationSites x : M.X.Lim) from (map_move relationSites _ (map_smul ((𝕊).side !y)) x).symm] at m ⊢
  rw [s.flat_other y m (s.full.move _ k) e]
  simp only [ev, od, moveHom_apply, Variety.move_move']
  congr 3; exact Function.Embedding.ext berth_relationSites

theorem flat_lies (y) (m : moveHom relationSites (od f) ∈ s.𝓢.sec (b - a)) : Lies unshared (s.flat y a b (moveHom relationSites (od f))).1 := by
  obtain ⟨T, -, lies⟩ := (s.direct y).lies
  refine model_off (s.model y) (s.full.move _ (s.maps y m)) ((lies_move berth (lies m (lies_move relationSites (Variety.lies_range_odd_oddEmbedding f)))).mono ?_)
  rintro _ ⟨_, ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩ | ⟨u, -, rfl⟩, rfl⟩
  exacts [by simp [berth_relationSites], by simp [berth_eq]]

theorem mirror : ∃ k : ℚ × ℚ → (consts M.X.Lim)ˣ, (∀ a, Lies unshared (k a).1.1) ∧ ∀ {a b f}, f ∈ s.𝓢.sec (b - a) → (k b).1 * s.flat false a b f = s.flat true a b f * (k a).1 := by
  obtain ⟨u, lies, e⟩ := (s.direct true).mirror (s.direct false) (s.model true) (s.model false) (fun _ _ _ m => ⟨s.maps true m, s.maps false m⟩) subset_rfl s.count
  refine ⟨fun a => Units.map (moveConsts (lift berth)).toMonoidHom (u a)⁻¹, fun a => (lies_move (lift berth) ((lies a).of (y := (u a)⁻¹.1.1) fun g e => ?_)).mono ?_, fun {a b f} m => ?_⟩
  · refine left_inv_eq_right_inv (a := (u a).1.1) ?_ (congrArg Subtype.val (u a).mul_inv)
    rw [← e, ← smul_mul', show (u a)⁻¹.1.1 * (u a).1.1 = 1 from congrArg Subtype.val (u a).inv_mul, smul_one]
  · rintro _ ⟨v, n, rfl⟩
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := TestsBoundedBy.even_or_odd v; swap; simp [unshared]
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := TestsBoundedBy.even_or_odd v
    exacts [(n ⟨v, rfl⟩).elim, by simp [unshared, berth_eq]]
  · rw [flat, flat, model_move (s.model _) s.full _ (s.maps _ m), model_move (s.model _) s.full _ (s.maps _ m)]
    refine (map_mul (moveConsts (lift berth)) ..).symm.trans (.trans (congrArg _ ?_) (map_mul (moveConsts (lift berth)) ..))
    exact (Units.inv_mul_eq_iff_eq_mul _).2 (((Units.eq_mul_inv_iff_mul_eq _).2 (e m).symm).trans (mul_assoc ..))

abbrev box (y : Bool) (Z : ℚ → Submodule Λ W) : SubquotientModule₂ (ℚ × ℚ) (𝕊).R Λ := (tensorSubquotient const (s.π y) ⊤ Z).pull (second y) (s.Φ y)

def row (y : Bool) (E : ℚ × ℚ) (f : κ → (𝕊).R) (D : ℚ × ℚ) : (κ → W) →ₗ[Λ] W := lin const fun i => s.flat y (D - E) D (moveHom relationSites (f i))

def cut (𝔞 : Gens (𝕊).R) : Set ((ℚ × ℚ) × (𝕊).R) := mult 𝕊 𝔞 ∩ s.𝓢.all

theorem cut_subset (𝔞) : s.cut 𝔞 ⊆ s.𝓢.all := Set.inter_subset_right

theorem act_cut (y) {𝔞 p} (m : p ∈ s.cut 𝔞) (D) : s.π y (second y (D - p.1)) (second y D) (ev (s.Φ y (D - p.1) D p.2)) = s.flat y (D - p.1) D p.2 :=
  (s.flat_off y (Graded.mem_sub m.2 D) (m.1.1.mono relationSites_subset)).symm

theorem ideal_pull (N : SubquotientModule₂ ℚ M.X.Lim Λ) (y) (sub : A ⊆ s.𝓢.all) (Z : ℚ → Submodule Λ N.V) (t T) :
    N.ideal (img y (s.Φ y) t A) Z T = (N.pull (second y) (s.Φ y)).ideal A (Z <| second y ·) (both y t T) := by
  rw [SubquotientModule₂.ideal, img, iSup_image]
  refine biSup_congr fun p m => ?_
  rw [← img_shift (s.direct y) (sub m) t T]; cases y <;> rfl

theorem below {N : SubquotientModule₂ ℚ M.X.Lim Λ} {m} (h : (N.mod N.top ⊥).Thick s.𝓡 G 𝕐 {0} m) (a : A ⊆ s.𝓢.all) (b : B ⊆ s.𝓢.all) (D) :
    G ((N.box (s.Φ true)).ideal A (N.top ·.2) D) ((N.box (s.Φ true)).ideal B (N.top ·.2) D) ≤ m * (.ofReal (ν true / M.X.tower.v) * (𝕊).space₂.excess (gens A) (gens B) (deg D)) := by
  obtain lt | le := lt_or_ge (τ true) D.1
  · refine (G.eq_zero (SubquotientModule₂.ideal_le_iff.2 fun p k ξ _ => ?_)).trans_le zero_le
    dsimp only; rw [(s.direct true).zero (Graded.mem_sub (a k) D) (.inr lt), show N.act _ _ 0 = 0 from h.zero ..]; exact zero_mem _
  have sub {A} (a : A ⊆ s.𝓢.all) : img true (s.Φ true) D.1 A ⊆ s.𝓡.all := Set.image_subset_iff.2 fun p m => by simpa using! s.maps true (Graded.mem_sub (a m) (D.1, 0))
  have := thick_ideal h (sub a) (sub b) D.2
  rwa [excess_idealInDegree_image (s.direct true) le a b, s.ideal_pull N true a, s.ideal_pull N true b] at this

end Stage

theorem Spans.eventually_full {𝔞 : Gens (𝕊).R} (h : Spans 𝕊 𝔞) : ∀ᶠ s in stages Q mem ν τ, ∀ D, (𝕊).space₂.excess 𝔞 (gens (s.cut 𝔞)) (deg D) = 0 := by
  obtain ⟨B, sub, count, z⟩ := h.exists_dense
  filter_upwards [stages_square (Graded.eventually_subset (sub.trans (mult_subset h.1)) count)] with s k D
  exact nonpos_iff_eq_zero.1 (((𝕊).space₂.excess_mono subset_rfl (Set.image_mono (Set.subset_inter sub k))).trans (z D).le)

variable [Fintype Ω] {a : DirectImageDegrees Q mem} {𝔞 𝔟 𝔠 : Ω → Gens (Q.square mem).R} {r ε : ℝ≥0∞}

theorem DirectImageDegrees.NearlyGeneratedBy.stages (h : a.NearlyGeneratedBy 𝔞 𝔟 𝔠 r ε) (eν : a.ν = ν a.y) (eτ : a.τ = τ a.y) {P : Stage Q mem ν τ → Prop}
    (k : ∀ {𝓢 Φ}, IsDirect Q mem a.y (ν a.y) (τ a.y) 𝓢 Φ → let F (𝔞 : Ω → Gens (𝕊).R) (ω) := img a.y Φ a.t (mult 𝕊 (𝔞 ω) ∩ 𝓢.all)
      Cert 𝕐 (F 𝔞) (F 𝔟) (F 𝔠) {a.w} a.𝓣 r ε → (∀ ω, F 𝔞 ω ∪ F 𝔟 ω ∪ F 𝔠 ω ⊆ (sections M.X.Lim).all) → (∀ ω, (F 𝔞 ω ∪ F 𝔟 ω ∪ F 𝔠 ω).Countable) →
        ∀ᶠ 𝓡 in (sections M.X.Lim).large, ∀ s : Stage Q mem ν τ, s.𝓢 = 𝓢 → s.Φ a.y = Φ → s.𝓡 = 𝓡 → P s) : ∀ᶠ s in stages Q mem ν τ, P s := by
  obtain ⟨A, B, C, h, sets⟩ := h
  refine eventually_stages.2 ((eventually_all.2 fun ω => Graded.eventually_subset (h.1 ω) (h.2 ω)).mono fun 𝓢 sub Φ direct => ?_)
  by_cases count : 𝓢.all.Countable; swap; exact .of_forall fun _ s e => (count (e ▸ s.count)).elim
  have cert := h.cert (Φ := fun _ => Φ a.y) fun ω => ⟨𝓢, by rw [eν, eτ]; exact direct _, sub ω⟩
  simp only [Set.union_subset_iff] at sub
  refine (k (direct a.y) ((cert.comp (η := 0) id (fun _ => 1) (fun i p m => (one_mul p.2).symm ▸ mem_rspan (Set.image_mono (Set.subset_inter (sets i).2.2.1 (sub i).1.2) m))
    (fun i p m => (one_mul p.2).symm ▸ mem_rspan (Set.image_mono (Set.subset_inter (sets i).2.2.2 (sub i).2) m)) fun T _ => ?_).mono le_rfl le_rfl (zero_add _).le)
      (fun ω => ?_) fun ω => ?_).mono fun _ h s x y => h s x (congrFun y _)
  · rw [show (LinearMap.pi fun i : Ω => (𝕐).act 1 ∘ₗ .proj (id i)) = .funLeft _ _ id from LinearMap.ext fun _ => funext fun _ => one_smul M.X.Lim _,
      gap_img (direct a.y) (eτ ▸ a.le) id (sub · |>.1.1) (fun _ => Set.inter_subset_right) fun _ => Set.inter_subset_right, gap_id]
    exact (mul_le_mul_right (Finset.sum_nonpos fun i _ => ((𝕊).space₂.excess_mono subset_rfl Set.subset_union_left).trans
      ((excess_le_of_left_eq_zero (excess_gens_eq_zero_of_subset_mult Set.inter_subset_left _)).trans ((sets i).1 _).le)) _).trans (mul_zero _).le
  all_goals simp only [img, ← Set.image_union, ← Set.union_inter_distrib_right]
  exacts [img_mem (direct a.y) Set.inter_subset_right, (count.mono Set.inter_subset_right).image _]

theorem DirectImageDegrees.NearlyGeneratedBy.eventually_le (h : a.NearlyGeneratedBy 𝔞 𝔟 𝔠 r ε) (ey : a.y = true) (eν : a.ν = ν true) (eτ : a.τ = τ true) :
    ∀ᶠ s in Layer.stages Q mem ν τ, ∀ ⦃N : SubquotientModule₂ ℚ M.X.Lim Λ⦄ ⦃G m⦄, N.Over s.𝓡 → (N.mod N.top ⊥).Thick s.𝓡 G 𝕐 {0} m → ∀ T ∈ a.𝓣,
      let I (𝔞) (Z : ℚ → Submodule Λ N.V) := (N.box (s.Φ true)).ideal (s.cut 𝔞) (Z ·.2) (a.t, T)
      ∑ ω, G (I (𝔞 ω) N.top) (I (𝔟 ω) N.top ⊔ I (𝔠 ω) N.bot) ≤ m * ε + r * N.len G (T - a.w) :=
  h.stages (ey ▸ eν) (ey ▸ eτ) fun _ cert sub count => (cert.eventually_le (Λ := Λ) sub count).mono fun _ le s => by
    rintro rfl rfl rfl N G m o thick T mT
    have := le o thick T mT
    simp only [fun 𝔞 => s.ideal_pull N a.y (A := mult 𝕊 𝔞 ∩ s.𝓢.all) Set.inter_subset_right] at this
    rwa [ey] at this

end FormsAsCovers.Blur.ModuleRanks.Layer
