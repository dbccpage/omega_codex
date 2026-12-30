import Gln.GaussianModel.RankTwo.Points.RandomPointsSample
import Gln.GaussianModel.RankTwo.Points.Values.VanishingMeanDefect
import Gln.GaussianModel.RankTwo.Points.Values.ExistenceUniqueness

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField

theorem tendsto_ae_iff {P : Type*} {w : Weight P} {u : P → ℝ} {a : ℝ} (b : Bdd u := by fun_prop) : Tendsto u w.ae (𝓝 a) ↔ (w fun z => |u z - a|) = 0 :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.trans (w.eq_zero_iff (f := fun z => |u z - a|) fun _ => abs_nonneg _).symm

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin K) {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

def fnEmb : SitedFieldEmbedding Ω (Fun K) := (Fun.map f).comp S.toFun

theorem fnEmb_apply (X : Ω.Sub ι) : fnEmb S f X = fnOver S f X := rfl

theorem fnOver_const {X : Ω.Sub ι} (c : S.const X) : fnOver S f X = Fun.const K (f (S.const.toLin X)) := by simp [fnOver, S.toFun_const c]

theorem fnOver_member (m) : fnOver S f (S.member m) = ulim _ fun n => f (S.const.toLin (S.value (S.generic n) m)) := by simp [fnOver, S.toFun_member]

variable [ValuedField K]

def fnField : SubField (Fun K) := (Fun.const K).range.adjoin fun m => fnOver S f (S.member m)

@[simp] theorem const_mem_fnField (C : K.Sub ι) : fnField S f (Fun.const K C) := SubField.adjoin_const ⟨C, trivial, rfl⟩

theorem fnOver_mem (X : Ω.Sub ι) : fnField S f (fnOver S f X) :=
  (SubField.adjoin_le (F := .preimage (fnEmb S f) (fnField S f))).2 ⟨fun _ _ _ c => (congrArg (fnField S f).Mem (fnOver_const S f c)).mpr (const_mem_fnField S f _),
    SubField.adjoin_self _ fun m => fnOver S f (S.member m)⟩ (show S.const.adjoin S.member X by rw [S.generate]; trivial)

variable {S f}

theorem _root_.RankTwoForms.Surf.IsChange.field_eq_fnField {T : Surf K} (h : S.surf.IsChange T f) : T.V.field = fnField S f := by
  obtain ⟨e, h⟩ := h
  refine le_antisymm (e.generate (T.const_eq ▸ SubField.le_adjoin ..) ?_) (SubField.adjoin_le.2 ⟨T.const_eq ▸ T.V.le, fun m => ?_⟩)
  · rintro ι _ _ ⟨X, -, rfl⟩; rw [h]; exact fnOver_mem S f X
  · have := e.field (X := S.toFun (S.member m)) ⟨_, trivial, rfl⟩
    rwa [h] at this

namespace Sample
variable {Q : Sample S f} {w : Weight Q.P} {X Y : (Fun K).Sub ι} {A B : Q.P → K.Sub ι} {T U : Set Site} {n : ℕ}

instance (m) : HasLim (Q.value · m) := .of_on S.countable (Q.on_value · m)

variable (Q w)

theorem values_const (C : K.Sub ι) : Q.Values w (Fun.const K C) fun _ => C := by
  simpa only [SitedFieldEmbedding.invOn_apply] using (Tracks.const ⟨C, trivial, rfl⟩ : Q.Values w (Fun.const K C) _)

theorem values_member (m) : Q.Values w (fnOver S f (S.member m)) (Q.value · m) := Tracks.gen (B := Q.value) m

theorem values_top : Q.Values w (⊤ : (Fun K).Sub ι) fun _ => ⊤ := by simpa using Q.values_const w (⊤ : K.Sub ι)
theorem values_bot : Q.Values w (⊥ : (Fun K).Sub ι) fun _ => ⊥ := by simpa using Q.values_const w (⊥ : K.Sub ι)

theorem values_of_const {C : Ω.Sub ι} (c : S.const C) : Q.Values w (fnOver S f C) fun _ => f (S.const.toLin C) := fnOver_const S f c ▸ Q.values_const w _

def Joint (A : (Fin n → Q.P) → K.Sub ι) : Prop :=
  ∃ X, Tracks (w.pow n).ae (fun _ => (Fun.const K).invOn) Q.joint (fun x => fnOver S f (S.member x.2)) A X

variable {Q w}

theorem values_of_tracks {X : Ω.Sub ι} (t : Tracks w.ae (fun _ => f.compPartialFieldEmb S.const.toLin) Q.value S.member A X) : Q.Values w (fnOver S f X) A :=
  t.transport (fnEmb S f) (.id K) tendsto_id (fun _ => Q.values_of_const w) (Q.values_member w)

theorem tracks_joint [w.IsMean] (a : Q.Values w X A) (i : Fin n) :
    Tracks (w.pow n).ae (fun _ => (Fun.const K).invOn) Q.joint (fun x => fnOver S f (S.member x.2)) (fun z => A (z i)) X :=
  Tracks.transport a (.id _) (.id K) (e := fun z : Fin n → Q.P => z i) (fun _ h => (w.ae_pow h).mono fun _ h => h i) (fun _ c => .const c)
    fun m => Tracks.gen (B := Q.joint) (i, m)

namespace IsGeneric
variable (h : Q.IsGeneric w)
include h

theorem exists_values_on (x : fnField S f X) (o : On T X) : ∃ (A : _) (_ : HasLim A), Q.Values w X A ∧ ∀ z, On T (A z) := by
  obtain ⟨A, a⟩ := h.type.exists_values x
  obtain ⟨U, u, c, o⟩ := On.exists_countable o
  obtain ⟨B, b, o⟩ := h.type.exists_values_on a c o
  exact ⟨B, .of_on c o, b, fun z => On.mono (o z) u⟩

theorem exists_values_between (x : fnField S f X) {M N} (lo : Fun.const K M ≤ X) (hi : X ≤ Fun.const K N) (c : T.Countable) (u : (U \ T).Infinite)
    (o : On T X) (m : On T M) (n : On T N) : ∃ A, Q.Values w X A ∧ ∀ z, On (T ∪ U) (A z) ∧ M ≤ A z ∧ A z ≤ N ∧ rk (A z) = rk X := by
  obtain ⟨A, a⟩ := h.type.exists_values x
  simpa only [SitedFieldEmbedding.invOn_apply] using h.type.exists_values_rk a (M := Fun.const K M) (N := Fun.const K N) ⟨M, trivial, rfl⟩ ⟨N, trivial, rfl⟩ lo hi c u o
    ((Fun.const K).on m) ((Fun.const K).on n)

theorem exists_values_le (x : fnField S f X) {N} (hi : X ≤ Fun.const K N) : ∃ (A : _) (_ : HasLim A), Q.Values w X A ∧ ∀ z, A z ≤ N ∧ rk (A z) = rk X := by
  obtain ⟨T, c, o, n⟩ := Site.exists_large ((eventually_on X).and (eventually_on N))
  obtain ⟨u, i, d⟩ := Site.exists_new ℕ c
  obtain ⟨A, a, k⟩ := h.exists_values_between (U := .range u) x (M := ⊥) (by simp) hi c
    (Set.infinite_of_injective_forall_mem i fun n => ⟨⟨n, rfl⟩, d n⟩) o (Class.bot _) n
  exact ⟨A, .of_on (c.union (Set.countable_range u)) (k · |>.1), a, (k · |>.2.2)⟩

theorem exists_values (x : fnField S f X) : ∃ (A : _) (_ : HasLim A), Q.Values w X A ∧ ∀ z, rk (A z) = rk X := by
  simpa only [le_top, true_and] using h.exists_values_le x (N := ⊤) (by simp)

theorem mean_rk (a : Q.Values w X A) : (w fun z => rk (A z)) = rk X := by
  have := h.isMean; simpa using w.eq_of_tendsto (h.type.tendsto_rk a)

theorem mean_excess₂ (a : Q.Values w X A) (b : Q.Values w Y B) : (w fun z => exc (A z) (B z)) = exc X Y := by
  have := h.isMean; simpa using w.eq_of_tendsto (h.type.tendsto_excess a b)

theorem mean_dist (a : Q.Values w X A) (b : Q.Values w Y B) : (w fun z => dist (A z) (B z)) = dist X Y := by
  have := h.isMean; simpa using w.eq_of_tendsto (h.type.tendsto_dist a b)

theorem values_iff (a : Q.Values w X A) : Q.Values w X B ↔ (w fun z => dist (B z) (A z)) = 0 :=
  ⟨fun b => (h.mean_dist b a).trans (dist_self X), fun e => Tracks.of_dist a ((tendsto_ae_iff).2 (by simpa))⟩

theorem eq_of_values (a : Q.Values w X A) (b : Q.Values w Y A) : X = Y := by simpa [eq_comm] using h.mean_dist a b

theorem le_of_values (a : Q.Values w X A) (b : Q.Values w Y B) (l : ∀ z, A z ≤ B z) : X ≤ Y := by
  rw [← excess_eq_zero₂, ← h.mean_excess₂ a b]; simp [excess_eq_zero₂.2 (l _)]

theorem share_eq (a : Q.Values w X A) (J) : w.share A J = exc (Fun.const K J) X := h.mean_excess₂ (Q.values_const w J) a

theorem type_const : TendsToType w.ae (fun _ => f.compPartialFieldEmb S.const.toLin) Q.value S.member := fun _ _ p m C c => by
  have := h.type.tendsto_rk (values_of_tracks (w := w) ((Tracks.sigma fun a => (Tracks.gen (B := Q.value) (m a)).copy (p a)).inf (.const c)))
  rwa [← fnEmb_apply, (fnEmb S f).rk_eq] at this

theorem tracks_iff {X : Ω.Sub ι} : Tracks w.ae (fun _ => f.compPartialFieldEmb S.const.toLin) Q.value S.member A X ↔ Q.Values w (fnOver S f X) A := by
  obtain ⟨B, b⟩ := h.type_const.exists_values (X := X) (by rw [S.generate]; trivial)
  exact ⟨values_of_tracks, fun a => b.of_dist (by simpa only [dist_self] using h.type.tendsto_dist a (values_of_tracks b))⟩

theorem lossless_joint {A : (Fin n → Q.P) → K.Sub ι} (a : Q.Joint w A) : Lossless (w.pow n) A :=
  have := h.isMean; a.elim fun _ => .of_tracks fun _ _ p x => lossless_iff.2 (h.losses p x)

theorem tendsto_loss_pi (a : Q.Values w X A) (n) (C : K.Sub (Fin n × ι)) :
    Tendsto (fun θ => w.pow n fun y => exc (Lin.Sub.pi fun i => A (y i)) C - excMod θ (Lin.Sub.pi fun i => A (y i)) C) atTop (𝓝 0) :=
  have := h.isMean
  lossless_iff.1 (h.lossless_joint ⟨_, Tracks.finsetInf (fun i => (tracks_joint a i).comap _) _⟩) C

theorem lossless (a : Q.Values w X A) : Lossless w A := by
  have := h.isMean
  simpa [Lossless, Weight.pow_succ_apply] using h.lossless_joint ⟨_, tracks_joint a (0 : Fin 1)⟩

theorem tendsto_loss (a : Q.Values w X A) (b : Q.Values w Y B) : Tendsto (fun θ => w fun z => exc (A z) (B z) - excMod θ (A z) (B z)) atTop (𝓝 0) :=
  have := h.isMean; (h.lossless (Tracks.prod a b)).excMod

theorem tendsto_loss_test (a : Q.Values w X A) (φ : Mat ι κ) : Tendsto (fun θ => w fun z => rk ((A z).map φ) - test θ φ (A z)) atTop (𝓝 0) :=
  have := h.isMean; (h.lossless a).test φ

theorem tendsto_excMod (a : Q.Values w X A) (b : Q.Values w Y B) : Tendsto (fun θ => w fun z => excMod θ (A z) (B z)) atTop (𝓝 (exc X Y)) := by
  simpa [h.mean_excess₂ a b] using (h.tendsto_loss a b).const_sub (exc X Y)

theorem tendsto_test (a : Q.Values w X A) (φ : Mat ι κ) : Tendsto (fun θ => w fun z => test θ φ (A z)) atTop (𝓝 (rk (X.map φ))) := by
  simpa [h.mean_rk (Tracks.map a φ)] using (h.tendsto_loss_test a φ).const_sub (rk (X.map φ))

theorem loss (p : α → Perm Site) (m : α → Member) (C) :
    Tendsto (fun θ => w fun z => exc (blockOf (Q.value z) p m) C - excMod θ (blockOf (Q.value z) p m) C) atTop (𝓝 0) :=
  h.tendsto_loss (Tracks.sigma fun a => Tracks.copy (Q.values_member w (m a)) (p a)) (Q.values_const w C)

end IsGeneric
end Sample
end RankTwoForms.Points
