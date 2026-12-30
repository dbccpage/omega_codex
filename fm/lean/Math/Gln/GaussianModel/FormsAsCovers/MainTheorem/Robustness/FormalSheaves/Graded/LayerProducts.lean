import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.FactorLengths
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.LayerSides

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 800000

variable {Ω Λ W ι κ : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] [Fintype κ] [Fintype Ω] {G : Gauge Λ} {ν : Bool → ℝ} {τ : Bool → ℚ}

theorem _root_.FormsAsCovers.Blur.True.IsScalar.moveHom_eq {R : Type} [OpField R] {s : R} (h : IsScalar s) (J) : moveHom J s = s := let ⟨_, e⟩ := exists_move_eq J s; e.trans (h.fixed _)

theorem len_prods {R R' 𝔻 : Type} [Sections R] [Ring R'] [AddCommGroup 𝔻] (const : consts R →+* Module.End Λ W) (φ : 𝔻 → 𝔻 → R' → consts R) (A B D) :
    G (prods const φ A ⊤ D) (prods const φ B ⊤ D) = G ((SubquotientModule₂.free const φ).ideal A ⊤ D) ((SubquotientModule₂.free const φ).ideal B ⊤ D) := rfl

variable (Q mem) in
def unsharedSection (y : Bool) (p : ℚ × M.X.Lim) : (ℚ × ℚ) × (𝕊).R := (both y 0 p.1, moveHom relationSites ((𝕊).side (!y) (od p.2 : M.X.Lim)))

theorem side_mem (y) {a : ℚ} {x : M.X.Lim} (m : x ∈ Blur.sec M.X.Lim a) : (𝕊).side (!y) x ∈ (𝕊).graded.sec (both y 0 a) := by cases y; exacts [fst_mem m, snd_mem m]

theorem scalar_side (y) {x : M.X.Lim} (h : IsScalar x) : IsScalar ((𝕊).side y x) := h.map ((𝕊).side y)

theorem unsharedSection_scalar (y a) {x : M.X.Lim} (h : IsScalar x) : unsharedSection Q mem y (a, x) = (both y 0 a, (𝕊).side (!y) x) := by
  unfold unsharedSection; dsimp only; rw [h.odd_eq_self, (scalar_side _ h).moveHom_eq]

namespace Stage
variable (s : Stage Q mem ν τ) (const : consts M.X.Lim →+* Module.End Λ W) {A : Set ((ℚ × ℚ) × (Q.square mem).R)} {𝔵 : Set (ℚ × M.X.Lim)} {D : ι → ℚ} {q : ι → κ → M.X.Lim}
  {U : ι → Submodule Λ (κ → W)} {a : ℚ} {x : M.X.Lim}

structure Has (a : ℚ) (x : M.X.Lim) : Prop where
  factor : x ∈ s.𝓡.sec a
  side (y : Bool) : moveHom relationSites ((𝕊).side (!y) x) ∈ s.𝓢.sec (both y 0 a)
  unsharedSection (y : Bool) : unsharedSection Q mem y (a, x) ∈ s.𝓢.all

theorem eventually_has (m : x ∈ Blur.sec M.X.Lim a) : ∀ᶠ s in stages Q mem ν τ, s.Has a x := by
  filter_upwards [stages_mem₁ m, eventually_all.2 fun y => stages_mem (graded_move relationSites (side_mem (Q := Q) (mem := mem) y m)),
    eventually_all.2 fun y => stages_mem (graded_move relationSites (side_mem (Q := Q) (mem := mem) (x := od x) y (Image.move_mem odd m)))] with s a b c using ⟨a, b, c⟩

abbrev times (y : Bool) (𝔞 : Gens (𝕊).R) : (ℚ × ℚ → Submodule Λ W) → ℚ × ℚ → Submodule Λ W := prods const (s.flat y) (s.cut 𝔞)

def rowsOn (y y' : Bool) (D : ι → ℚ) (q : ι → κ → M.X.Lim) (U : ι → Submodule Λ (κ → W)) (E : ℚ × ℚ) : Submodule Λ W :=
  ⨆ r, rowOf const (s.flat y') (both y 0 (D r)) (fun i => moveHom relationSites ((𝕊).side (!y) (q r i))) (fun _ => U r) E

def null (y : Bool) (a : ℚ) (x : M.X.Lim) (D : ι → ℚ) (q : ι → κ → M.X.Lim) (U : ι → Submodule Λ (κ → W)) : ℚ × ℚ → Submodule Λ W :=
  colon const (s.flat y) (unsharedSection Q mem true (a, x)) (s.rowsOn const true y D q U)

theorem flat_side (y) (k : x ∈ s.𝓡.sec a) (m : moveHom relationSites ((𝕊).side (!y) x) ∈ s.𝓢.sec (both y 0 a)) (E) :
    s.flat y (E - both y 0 a) E (moveHom relationSites ((𝕊).side (!y) x)) = s.flat y E E 1 * s.π y (second y E - a) (second y E) (od x) := by
  have e : second y (E - both y 0 a) = second y E - a := by cases y <;> rfl
  rw [s.flat_relationSites y (by rwa [sub_sub_cancel]) (by rwa [e, sub_sub_cancel]) (by cases y <;> exact sub_zero _), e]

theorem prods_unsharedSection (y) (a : A ⊆ s.𝓢.all) (h : ∀ p ∈ 𝔵, s.Has p.1 p.2) :
    prods const (s.flat y) A (prods const (s.flat y) (unsharedSection Q mem y '' 𝔵) ⊤) = prods const (s.flat y) A (spread const (s.π y) 𝔵 <| second y ·) := by
  refine .trans (congrArg _ (funext fun E => ?_)) (prods_proj (s.isRep y) a)
  simp only [spread, prods, iSup_image, Submodule.map_iSup, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul const]
  exact biSup_congr fun p m => congrArg (fun c => Submodule.map (const c) ⊤) (s.flat_side y (x := od p.2) (s.full.move odd (h p m).1) ((h p m).unsharedSection y) E)

theorem prods_img (y 𝔞) (Z : ℚ → Submodule Λ W) (t T) : prods const (evens (s.π y)) (img y (s.Φ y) t (s.cut 𝔞)) Z T = s.times const y 𝔞 (Z <| second y ·) (both y t T) :=
  (s.ideal_pull (tensorSubquotient const (s.π y) ⊤ ⊥) y (s.cut_subset 𝔞) Z t T).trans (s.ideal_box const y ⊥ ..)

theorem rowsOn_eq (y) (h : ∀ r i, s.Has (D r) (q r i)) : s.rowsOn const y y D q U = fun E => (rel const (s.π y) D q U (second y E)).map (const (s.flat y E E 1)) := by
  ext1 E
  simp only [rowsOn, rel, rowOf, Submodule.map_iSup, ← Submodule.map_comp, fun r i => s.flat_side y (h r i).1 ((h r i).side y) E]
  exact iSup_congr fun r => congrArg (Submodule.map · _) (LinearMap.ext fun _ => (lin_left ..).symm)

theorem exists_mirror : ∃ k, IsMirror s.𝓢 (s.flat false) (s.flat true) k := s.mirror.imp fun _ h => ⟨h.1, h.2⟩

theorem le_null (h : ∀ r i, s.Has (D r) (q r i)) (m : s.Has a x) (c : IsScalar x) :
    (colon const (evens (s.π true)) (a, x) (rel const (s.π true) D q U) ·.2) ≤ s.null const true a x D q U := fun E ξ i => by
  have := s.flat_side true (x := od x) (s.full.move odd m.1) (m.unsharedSection true) (E + both true 0 a)
  rw [add_sub_cancel_right] at this
  rw [null, s.rowsOn_eq const true h]
  refine ⟨_, i, .trans ?_ (congrArg (const · ξ) this).symm⟩
  simp only [map_mul const, evens, c.odd_eq_self, c.ev_eq, second, both, Bool.cond_true, Prod.snd_add, add_sub_cancel_right]; rfl

theorem scalar_le {Z : ℚ → Submodule Λ W} (st : (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z) {p} (m : p ∈ s.𝓢.all) (c : IsScalar p.2) (E) :
    prods const (s.flat true) {p} (Z ·.2) E ≤ Z E.2 := by
  rw [prods_singleton, s.flat_off true (Graded.mem_sub m E) (.of_fixed c.fixed)]
  exact Submodule.map_le_iff_le_comap.2 (st (s.maps true (Graded.mem_sub m E)))

theorem times_le {Z : ℚ → Submodule Λ W} (st : (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z) (𝔞 E) : s.times const true 𝔞 (Z ·.2) E ≤ Z E.2 :=
  prods_le.2 fun p m ξ x => by rw [← s.act_cut true m]; exact st (s.maps true (Graded.mem_sub m.2 E)) ξ x

theorem relationSites_comm {𝔞 p} (m : p ∈ s.cut 𝔞) (f : (𝕊).R) : Commute (moveHom relationSites f) p.2 :=
  ((lies_move relationSites (Nominal.lies f)).apart (m.1.1.mono relationSites_subset) (by simpa using disjoint_compl_right)).comm

theorem relationSites_le (y 𝔞) {y' p} (m : unsharedSection Q mem y' p ∈ s.𝓢.all) : prods const (s.flat y) {unsharedSection Q mem y' p} (s.times const y 𝔞 ⊤) ≤ s.times const y 𝔞 ⊤ :=
  (prods_comm (s.isRep y) (Set.singleton_subset_iff.2 m) (s.cut_subset 𝔞) fun _ e _ k => e ▸ s.relationSites_comm k _).trans_le (prods_mono subset_rfl le_top)

theorem times_after {J : Type} [LinearOrder J] (y) (𝔪 : J → Gens (𝕊).R) (𝔫 j E) :
    s.times const y (.after 𝔪 j ∪ 𝔫) ⊤ E ≤ s.times const y 𝔫 ⊤ E ⊔ ⨆ i > j, s.times const y (𝔪 i) ⊤ E := by
  refine prods_le.2 fun p ⟨⟨off, g, m, eq⟩, x⟩ ξ _ => ?_
  obtain m | m := m
  · obtain ⟨i, lt, m⟩ := Set.mem_iUnion₂.1 m
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem lt (mem_prods (A := s.cut _) ⟨⟨off, g, m, eq⟩, x⟩ rfl trivial)))
  · exact Submodule.mem_sup_left (mem_prods (A := s.cut _) ⟨⟨off, g, m, eq⟩, x⟩ rfl trivial)

theorem laws {Z} (st : (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z) : (tensorSubquotient const (s.π true) ⊤ Z).Over s.𝓡 := ⟨(rep_evens (s.model true) s.full).map const, SubquotientModule₂.stable_top, st⟩

theorem box_ideal (Z 𝔞 Y E) : ((tensorSubquotient const (s.π true) ⊤ Z).box (s.Φ true)).ideal (s.cut 𝔞) Y E = s.times const true 𝔞 Y E := s.ideal_box const true Z 𝔞 Y E

theorem near_le {𝔪 : Gens (𝕊).R} {B} {m : ℝ≥0} (off : ∀ p ∈ 𝔪, Lies (Set.range spare)ᶜ p.2) (on : ∀ p ∈ B, ∃ f, moveHom relationSites f = p.2) (mB : B ⊆ s.𝓢.all)
    (l : .ofReal (ν false / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m) (𝔞 𝔞' E) :
    G (s.times const true 𝔪 (prods const (s.flat true) B ⊤) E) (s.times const true 𝔞 ⊤ E ⊔ s.times const true 𝔞' ⊤ E) ≤
      m * (.ofReal (ν true / M.X.tower.v) * (𝕊).space₂.excess (𝔪.mul (gens B)) (gens (s.cut 𝔞 ∪ s.cut 𝔞')) (deg E)) := by
  unfold times; rw [prods_prods (s.isRep true) (s.cut_subset _) mB, ← prods_union, len_prods]
  refine (s.below_flat const l (A := .image2 (fun p q : (ℚ × ℚ) × (𝕊).R => (p.1 + q.1, p.2 * q.2)) (s.cut 𝔪) B) (Set.image2_subset_iff.2 fun p x q y => s.𝓢.mul_mem x.2 (mB y))
      (Set.union_subset (s.cut_subset 𝔞) (s.cut_subset 𝔞')) E).trans <|
    mul_le_mul_right (mul_le_mul_right (excess_le_of_left_eq_zero (excess_eq_zero_of_multiples (Set.forall_mem_image.2 (Set.forall_mem_image2.2 fun p x q y => ?_)) _)) _) _
  obtain ⟨l, g, mg, c, mc, e⟩ := x.1
  obtain ⟨f, ef⟩ := on q y
  refine ⟨(g.1 + deg q.1, g.2 * q.2), Set.mem_image2_of_mem mg (Set.mem_image_of_mem (Prod.map deg id) y), c, by simpa only [Prod.map_fst, map_add, add_sub_add_right_eq_sub] using mc, ?_⟩
  have : Commute (moveHom relationSites f) g.2 := ((lies_move relationSites (Nominal.lies f)).apart ((off g mg).mono relationSites_subset) (by simpa using disjoint_compl_right)).comm
  dsimp only [Prod.map, id]; rw [← ef, ← (s.relationSites_comm x f).eq, ← this.eq, ← e, mul_assoc]

end Stage

theorem DirectImageDegrees.CopiesNearlyGenerated.eventually_near (const : consts M.X.Lim →+* Module.End Λ W) {a : DirectImageDegrees Q mem} {𝔟 𝔪 : Ω → Gens (𝕊).R} {r ε N T} {B : Ω → Set ((ℚ × ℚ) × (𝕊).R)} {m : ℝ≥0}
    (near : a.CopiesNearlyGenerated (fun ω => (𝔪 ω).mul (gens (B ω))) 𝔟 𝔪 N r ε) (ea : a.y = true ∧ a.ν = ν true ∧ a.τ = τ true ∧ T ∈ a.𝓣) (sb : ∀ ω, Spans 𝕊 (𝔟 ω))
    (off : ∀ ω, ∀ p ∈ 𝔪 ω, Lies (Set.range spare)ᶜ p.2) (on : ∀ ω, ∀ p ∈ B ω, ∃ f, moveHom relationSites f = p.2) (l : .ofReal (ν false / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m) :
    ∀ᶠ s in stages Q mem ν τ, (∀ ω, B ω ⊆ s.𝓢.all) → ∀ Z, (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z →
      N * ∑ ω, G (s.times const true (𝔪 ω) (prods const (s.flat true) (B ω) ⊤) (a.t, T)) (s.times const true (𝔟 ω) ⊤ (a.t, T) ⊔ s.times const true (𝔪 ω) (Z ·.2) (a.t, T)) ≤
        m * ε + r * (tensorSubquotient const (s.π true) ⊤ Z).len G (T - a.w) := by
  filter_upwards [near.eventually_le (Λ := Λ) sb ea.1 ea.2.1 ea.2.2.1] with s near mB Z st
  replace near := near (P := tensorSubquotient const (s.π true) ⊤ Z) (s.laws const st) (s.thick const true l) T ea.2.2.2
  dsimp only at near; simp only [s.box_ideal] at near
  exact near _ fun ω 𝔞 𝔞' => s.near_le const (off ω) (on ω) (mB ω) l 𝔞 𝔞' _

end FormsAsCovers.Blur.ModuleRanks.Layer
