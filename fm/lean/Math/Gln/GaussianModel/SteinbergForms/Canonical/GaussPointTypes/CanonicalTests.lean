import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.PencilLength
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Osgood
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.ExpressionTests
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.Proportional

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open Maass.Adic (Scalars)

variable {I ι κ α J : Type} [Finite ι] [Finite κ] [Finite α] {s θ ε D : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {X Y : K.Mod ι} {X' Y' : K.Mod κ}

def Almost (ε : ℝ) (X Y : K.Mod ι) : Prop := X ≤ ball 0 ∧ gens (twist ε X) Y ≤ ε

theorem Almost.map (h : Almost ε X Y) (f : Mat ι κ) : Almost ε (X.map f) (Y.map f) := ⟨map_le_ball f h.1, by
  have := h.1
  rw [Hom.map_map, gens_map]; exact (gens_mono le_rfl (Lin.Sub.map_le_iff.1 le_rfl)).trans h.2⟩

theorem Almost.inf (h : Almost ε X Y) (k : Almost ε X' Y') (f : Mat ι κ) : Almost (ε + ε) (X ⊓ X'.comap f) (Y ⊓ Y'.comap f) := by
  have p := (gens_nonneg ..).trans h.2
  have := h.1; have := k.1
  refine ⟨inf_le_left.trans h.1, ?_⟩
  have a : twist (ε + ε) (X ⊓ X'.comap f) ≤ twist ε X ⊓ (twist ε X').comap f := (twist_le_twist (le_add_of_nonneg_left p) le_rfl).trans (by simp)
  generalize twist (ε + ε) (X ⊓ X'.comap f) = Z at a
  have : Z ≤ ball 0 := (a.trans inf_le_left).trans ((twist_le _ p).trans h.1)
  refine (gens_triangle Z (Z ⊓ Y) _).trans (add_le_add ((gens_inf ..).trans_le ((gens_mono (a.trans inf_le_left) le_rfl).trans h.2)) ?_)
  refine (gens_mono le_rfl (inf_le_inf_right (Y'.comap f) (inf_le_right (a := Z)))).trans ?_
  rw [gens_inf, ← gens_map]
  exact (gens_mono (Lin.Sub.map_le_iff.2 (inf_le_left.trans (a.trans inf_le_right))) le_rfl).trans k.2

theorem Almost.len_le (h : Almost ε X Y) (y : Y ≤ ball 0) (q : 0 ≤ θ) : len X (ball θ) ≤ len Y (ball θ) + ε * (Nat.card ι + θ) := by
  have p := (gens_nonneg ..).trans h.2
  have x := h.1
  have l : twist θ (twist ε X) ≤ Y ⊔ ball θ := le_sup_of_le_right (by grw [twist_le X p, x]; simp)
  grw [len_triangle X (twist ε X) _ ⟨ε, le_rfl⟩, len_twist_self X p, len_triangle (twist ε X) (Y ⊔ ball θ) _, len_sup, len_le_mul_gens q l,
    gens_mono le_rfl le_sup_left, h.2, rk_le_card]
  linarith

theorem len_ball_sub_mem {Y : K.Mod Unit} (y : Y ≤ ball 0) (p : 0 ≤ s) (l : s ≤ θ) :
    len Y (ball θ) - len Y (ball s) ∈ Set.Icc ((θ - s) * rk (lead s Y)) ((θ - s) * rk (lead θ Y)) := by
  have m := monotone_rk_lead Y
  rw [len_ball y p, len_ball y (by linarith), intervalIntegral.integral_interval_sub_left m.intervalIntegrable m.intervalIntegrable]
  exact ⟨by simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l intervalIntegrable_const m.intervalIntegrable fun _ h => m h.1,
    by simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l m.intervalIntegrable intervalIntegrable_const fun _ h => m h.2⟩

theorem almost_ball {Y : K.Mod Unit} {a b} (y : Y ≤ ball 0) (l : s ≤ a + ε) (u : b ≤ s + ε) (lo : rk (lead a Y) ≤ ε) (hi : 1 - ε ≤ rk (lead b Y)) :
    Almost ε (ball s ⊓ ball 0) Y ∧ Almost ε Y (ball s) := by
  refine ⟨⟨inf_le_right, (gens_mono (Y := twist b (lat ⊤)) (by grw [inf_le_left]; simpa [lat, add_comm] using ball_le_ball u) le_rfl).trans ?_⟩, y, ?_⟩
  · rw [← gens_twist (-b), twist_twist, neg_add_cancel, twist_zero, gens_lat]; simp [lead] at hi ⊢; linarith
  rw [← gens_twist (-ε), twist_twist, neg_add_cancel, twist_zero, twist_ball]
  exact (Sheets.Valuations.gens_ball_le y _).trans ((monotone_rk_lead Y (by linarith)).trans lo)

end

variable {K : I → Lin} [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] (P : ∀ {ι : Type} [Finite ι], (∀ p, (K p).Sub ι) → Prop)

variable {P} in
theorem Closed.bot (cl : Closed P) : P (ι := ι) fun _ => ⊥ := by simpa using cl.map (0 : Mat Unit ι) cl.top

def Agree : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, P X → ∀ θ > 0, ∀ p q, test θ f (X p) = test θ f (X q)

def IsImage (M : ∀ p, (K p).Mod ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (X : ∀ p, (K p).Sub κ) (f : Mat κ ι), P X ∧ ∀ p, M p = (lat (X p)).map f

def Pure : Prop := ∀ s > 0, ∀ ε > 0, ∃ N : ∀ p, (K p).Mod Unit, IsImage P N ∧ ∀ p, Almost ε (ball s) (N p) ∧ Almost ε (N p) (ball s)

inductive Boxed : ∀ {ι : Type} [Finite ι], (∀ p, (K p).Mod ι) → Prop
  | lat {ι : Type} [Finite ι] {X : ∀ p, (K p).Sub ι} : P X → Boxed fun p => lat (X p)
  | unit {s : ℝ} : 0 < s → Boxed (ι := Unit) fun _ => ball s
  | inf {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {M N} : Boxed M → Boxed N → Boxed fun p => M p ⊓ (N p).comap f
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {M} : Boxed M → Boxed fun p => (M p).map f

variable {P} {M N : ∀ p, (K p).Mod ι}

theorem IsImage.len_eq (a : Agree P) (z : 0 < θ) (p q) : IsImage P M → len (M p) (ball θ) = len (M q) (ball θ)
  | ⟨_, _, _, f, m, e⟩ => by rw [e, e, ← mul_test, ← mul_test, a f m θ z p q]

namespace Boxed
variable (cl : Closed P)

theorem congr (h : Boxed P M) (e : ∀ p, M p = N p) : Boxed P N := funext e ▸ h

include cl

protected theorem ball (p : 0 ≤ s) : Boxed P (ι := ι) fun _ => ball s := by
  have top : Boxed P (ι := ι) fun _ => ball 0 := (lat cl.top).congr (by simp)
  obtain rfl | p := p.eq_or_lt
  · exact top
  have := Fintype.ofFinite ι
  have k (S : Finset ι) : Boxed P fun p => ball 0 ⊓ S.inf fun i => (ball s : (K p).Mod Unit).comap (.pull fun _ => i) := by
    induction S using Finset.cons_induction with
    | empty => simpa
    | cons i S _ h => exact (h.inf (.pull fun _ => i) (.unit p)).congr fun _ => by rw [Finset.inf_cons]; ac_rfl
  exact (k .univ).congr fun _ => by rw [← inf_of_le_right (ball_le_ball (ι := ι) p.le)]; congr 1; ext; simp [mem_ball_iff (ι := ι), Function.comp_def]

theorem le_ball (h : Boxed P M) (p) : M p ≤ ball 0 := by
  induction h with
  | lat => simp
  | unit p => exact ball_le_ball p.le
  | inf _ _ _ h => exact inf_le_left.trans h
  | map f _ h => exact map_le_ball f h

theorem sup (h : Boxed P M) (k : Boxed P N) : Boxed P fun p => M p ⊔ N p := ((((Boxed.ball cl le_rfl).inf .fst h).inf .snd k).map (.fst + .snd)).congr fun p => by
  rw [Lin.Sub.sup_eq_map, inf_assoc]
  exact congrArg _ (inf_of_le_right ((Lin.Sub.prod_mono (h.le_ball cl p) (k.le_ball cl p)).trans (ball_prod _).le))

protected theorem twist (h : Boxed P M) (p : 0 ≤ s) : Boxed P fun p => twist s (M p) := by
  induction h with
  | @lat ι _ _ m =>
    refine ((lat m).inf (1 : Mat ι ι) (.ball cl p)).congr fun q => ?_
    have e {ι : Type} [Finite ι] (Y : (K q).Mod ι) : Y.comap (1 : Mat ι ι) = Y := by ext; simp
    rw [e]; simp [ValuedField.lat, inf_assoc, p]
  | unit q => exact (unit (add_pos_of_nonneg_of_pos p q)).congr (by simp)
  | inf f _ _ h k => exact (h.inf f k).congr (by simp)
  | map f _ h => exact (h.map f).congr (by simp)

theorem near (pure : Pure P) (h : Boxed P M) (z : 0 < ε) : ∃ N, IsImage P N ∧ ∀ p, Almost ε (M p) (N p) ∧ Almost ε (N p) (M p) := by
  induction h generalizing ε with
  | @lat _ _ X m => exact ⟨fun p => ValuedField.lat (X p), ⟨_, _, _, 1, m, by simp⟩, fun p => and_self_iff.2 ⟨by simp, (gens_of_le (twist_le _ z.le)).trans_le z.le⟩⟩
  | unit p => exact pure _ p _ z
  | map g _ h =>
    obtain ⟨N, ⟨_, _, X, f, m, e⟩, h⟩ := h z
    exact ⟨_, ⟨_, _, X, g.comp f, m, fun _ => by simp only [e, Lin.Sub.map_map]⟩, fun p => (h p).imp (·.map g) (·.map g)⟩
  | inf h _ _ a b =>
    obtain ⟨⟨M, ⟨_, _, X, f, x, e⟩, a⟩, N, ⟨_, _, Y, g, y, e'⟩, b⟩ := And.intro (a (half_pos z)) (b (half_pos z))
    refine ⟨fun p => M p ⊓ (N p).comap h, ⟨_, _, fun p => (X p).prod (Y p) ⊓ Lin.Sub.ker ((h.comp f).comp .fst - g.comp .snd), f.comp .fst,
      cl.inf (cl.inf (cl.comap .fst x) (cl.comap .snd y)) (cl.comap ((h.comp f).comp .fst - g.comp .snd) cl.bot), fun p => ?_⟩,
      fun p => add_halves ε ▸ ⟨(a p).1.inf (b p).1 h, (a p).2.inf (b p).2 h⟩⟩
    simp only [e, e']
    rw [← lat_inf_ker, lat_prod, ← Lin.Sub.map_map, ← Lin.Sub.map_inf_comap]; congr 1
    ext u; rw [Lin.Sub.mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero, and_assoc, eq_comm (a := h.app _)]

variable (pure : Pure P) (agree : Agree P)
include pure agree

theorem len_eq (h : Boxed P M) (z : 0 < θ) (p q) : len (M p) (ball θ) = len (M q) (ball θ) := by
  suffices k : ∀ p q, len (M p) (ball θ) ≤ len (M q) (ball θ) from (k ..).antisymm (k ..)
  refine fun p q => le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨N, i, a⟩ := h.near cl pure (ε := ε / 2 / (Nat.card ι + θ)) (by positivity)
  grw [(a p).1.len_le (a p).2.1 z.le |>.trans_eq (by rw [i.len_eq agree z p q]), (a q).2.len_le (a q).1.1 z.le]
  apply le_of_eq; field_simp; ring

variable [Countable I] {z : J → ∀ p, Scalars (K p)} (s0 : 0 ≤ s) (ord : ∀ p r, Order (z r p) s) (far : ∀ p, Pairwise fun a b => Order (z a p - z b p) s)
include s0 ord far

theorem len_graph {M : ∀ p, (K p).Mod (α × (Unit ⊕ Unit))} (h : Boxed P M) (d : 0 < D) : ∀ᶠ r in cocountable, ∀ p q,
    len (M p) (ball D ⊔ sub (.pi fun _ => (z r p).val.graph)) = len (M q) (ball D ⊔ sub (.pi fun _ => (z r q).val.graph)) := by
  let u : Mat (α × (Unit ⊕ Unit)) α := .pull (·, .inr ())
  let v : Mat (α × (Unit ⊕ Unit)) α := .pull (·, .inl ())
  have e (r p) : ball D ⊔ sub (.pi fun _ => (z r p).val.graph) = (pencil u v (z r p)).submodulePreimage (ball D) := by
    have k (x) : x ∈ sub (.pi fun _ : α => (z r p).val.graph) ↔ u.app x = z r p • v.app x := by
      simp [Hom.map_graph, Lin.Map.mem_graph, val_apply, funext_iff, Unique.forall_iff, u, v, eq_comm]
    refine le_antisymm (sup_le (fun x m => ?_) fun x m => ?_) fun x m => ?_ <;> rw [mem_preact, pencil_apply] at *
    · exact sub_mem (ball_le_comap u D m) (twist_le _ s0 ((ord p r).2.2 (ball_le_comap v D m)))
    · simp [(k x).1 m]
    refine Lin.Sub.mem_sup.2 ⟨fun a => a.2.elim 0 fun _ => (u.app x - z r p • v.app x) a.1, mem_ball_iff.2 ?_, _, (k _).2 ?_, add_sub_cancel ..⟩
    · rintro ⟨a, _ | _⟩; exacts [zero_mem _, mem_ball_iff.1 m a]
    · ext; simp [u, v]
  have w (j) : Boxed P fun p => wongSequence s D (M p) u v j := by
    induction j with
    | zero => exact .ball cl d.le
    | succ j k => exact (((h.inf u k).map v).twist cl s0).sup cl (.ball cl d.le)
  filter_upwards [eventually_countable_forall.2 fun p => tendsto_len_wongSequence (D := D) u v (ord p) (far p) (h.le_ball cl p)] with r t p q
  rw [e, e]
  exact tendsto_nhds_unique (t p) ((t q).congr fun j => by rw [(w _).len_eq cl pure agree d q p, h.len_eq cl pure agree d q p, (h.inf u (w j)).len_eq cl pure agree d q p])

theorem _root_.SteinbergForms.Canonical.Types.test_graph {R : ∀ p, (K p).Sub (α × (Unit ⊕ Unit) ⊕ ι)} (h : P R) (f : Mat ι κ) (θ0 : 0 < θ) : ∀ᶠ r in cocountable, ∀ p q,
    test θ f (pack (R p) (.pi fun _ => (z r p).val.graph)) = test θ f (pack (R q) (.pi fun _ => (z r q).val.graph)) := by
  have cuts {D} (d : 0 < D) {N : ∀ p, (K p).Mod (α × (Unit ⊕ Unit) ⊕ ι)} (h : Boxed P fun p => twist D (N p)) : ∀ᶠ r in cocountable, ∀ p q,
      cut D (N p) (.pi fun _ => (z r p).val.graph) = cut D (N q) (.pi fun _ => (z r q).val.graph) := by
    have e (p X) : cut D (N p) X = len (twist D (N p)) (ball (D + D)) - len ((twist D (N p)).map .fst) (ball (D + D) ⊔ sub X) := by
      have b := h.le_ball cl p
      have := map_le_ball .fst b
      have := twist_le_iff.1 b
      rw [len_eq_of_le_right _ (ball_le_near (D := D + D) X), len_map _ _ _, add_sub_cancel_left, cut, ← len_twist D _ _]; simp
    exact ((h.map .fst).len_graph cl pure agree s0 ord far (add_pos d d)).mono fun r k p q => by rw [e, e, k p q, h.len_eq cl pure agree (add_pos d d) p q]
  have rough {D} (d : 0 < D) : Boxed P fun p => twist D (rough (ball D ⊔ sub (R p)) D .snd) :=
    (((Boxed.ball cl (add_pos d d).le).sup cl (lat h)).inf .snd (.ball cl d.le)).congr fun p => by
      rw [ValuedField.lat, ← sup_inf_assoc_of_le _ (ball_le_ball (add_pos d d).le), inf_comm _ (ball 0)]; simp [rough]
  have pos (n : ℕ) : 0 < θ + n := by positivity
  filter_upwards [eventually_countable_forall.2 fun n => cuts (pos n) (rough (pos n)), eventually_countable_forall.2 fun n => cuts (pos n)
    (N := fun p => Types.rough (ball (θ + n) ⊔ sub (R p)) (θ + n) .snd ⊓ ((ball θ).comap f).comap .snd)
    (((rough (pos n)).inf (f.comp .snd) (.ball cl (add_pos (pos n) θ0).le)).congr (by simp [Lin.Sub.comap_comap]))] with r a b p q
  have lim (p) (X) (η) (e : 0 < η) := ((tendsto_atTop_add_const_left _ θ tendsto_natCast_atTop_atTop).eventually (eventually_error (R p) X e)).mono fun n l =>
    (mark_near (R p) X ((ball θ).comap f) θ0 (le_add_of_nonneg_right n.cast_nonneg)).trans (mul_le_mul_of_nonneg_left l two_pos.le)
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨n, u, v⟩ := ((lim p (.pi fun _ => (z r p).val.graph) (ε / 4) (by positivity)).and (lim q (.pi fun _ => (z r q).val.graph) (ε / 4) (by positivity))).exists
  simp only [mark, sup_of_le_left (ball_le_comap f θ), abs_le] at u v
  rw [a n p q, b n p q] at u
  rw [test, test, len_map _ _ _, len_map _ _ _]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Boxed

open Sheets.Valuations in
theorem pure_of_small {E : Lin} [Tensor E] (e : ∀ p, SitedFieldEmbedding E (K p)) (mem : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), P (e · X)) (agree : Agree P) {o}
    (small : ∀ δ > 0, ∃ (κ : Type) (_ : Finite κ) (f : Mat κ Unit) (X : _), ∃ a > 0, rk (lead a ((lat (e o X)).map f)) < rk (lead δ ((lat (e o X)).map f))) : Pure P := by
  intro s s0 ε ε0
  obtain ⟨δ, δ0, l⟩ := exists_between (lt_min (div_pos ε0 four_pos) (div_pos s0 four_pos))
  rw [lt_min_iff] at l
  obtain ⟨κ, _, f, X, a, a0, lt⟩ := small δ δ0
  have mono := monotone_rk_lead ((lat (e o X)).map f)
  let S := {t | rk (lead a ((lat (e o X)).map f)) < rk (lead t ((lat (e o X)).map f))}
  have low : a ∈ lowerBounds S := fun _ h => (mono.reflect_lt h).le
  have x0 := a0.trans_le (le_csInf ⟨δ, lt⟩ low)
  have xδ : sInf S ≤ δ := csInf_le ⟨a, low⟩ lt
  obtain ⟨k, k0, k1, k2⟩ : ∃ k : ℕ, 0 < k ∧ s ≤ k * sInf S ∧ k * sInf S ≤ s + δ := ⟨⌈s / sInf S⌉₊, by positivity, (div_le_iff₀ x0).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ x0.ne']; linarith⟩
  obtain ⟨η, η0, h⟩ := exists_between (lt_min x0 (div_pos δ0 (Nat.cast_pos.2 k0)))
  rw [lt_min_iff, lt_div_iff₀' (by positivity)] at h
  obtain ⟨t, mt, near⟩ := exists_lt_of_csInf_lt (s := S) ⟨δ, lt⟩ (lt_add_of_pos_right _ η0)
  have gap : Gap ⟨fun _ => True, trivial, by simp, by simp, by simp⟩ ⟨K o, e o⟩ ⟨K o, e o⟩ (sInf S - η) (sInf S + η) :=
    ⟨by linarith, by positivity, _, _, ((not_lt.1 (notMem_of_lt_csInf (s := S) (sub_lt_self _ η0) ⟨a, low⟩)).trans_lt mt).trans_le (mono near.le),
      fun v => (lat (v.emb X)).map f, ⟨_, _, X, f, trivial, fun _ => rfl⟩, rfl, rfl⟩
  obtain ⟨_, _, lo, hi, N, ⟨κ, _, X, f, -, eq⟩, rfl, rfl⟩ := (gap.nsmul k0).sharp ε0
  rw [eq] at lo hi
  have im : IsImage P fun p => (lat (e p X)).map f := ⟨_, _, _, f, mem X, fun _ => rfl⟩
  have cmp (p q) {t} (z : 0 < t) : rk (lead t ((lat (e p X)).map f)) ≤ rk (lead (t + δ) ((lat (e q X)).map f)) := by
    have k (p) := len_ball_sub_mem (map_le_ball f (lat_le_ball (e p X))) z.le (le_add_of_nonneg_right δ0.le)
    have := (k p).1
    rw [im.len_eq agree z p q, im.len_eq agree (add_pos z δ0) p q] at this
    exact le_of_mul_le_mul_left (this.trans (k q).2) (by simpa)
  refine ⟨_, im, fun p => ?_⟩
  simpa [s0.le] using almost_ball (s := s) (map_le_ball f (lat_le_ball (e p X))) (a := k * (sInf S - η) - δ) (by linarith) (by linarith)
    ((cmp p o (by linarith)).trans (by rwa [sub_add_cancel])) (hi.trans (cmp o p (by positivity)))

end SteinbergForms.Canonical.Types
