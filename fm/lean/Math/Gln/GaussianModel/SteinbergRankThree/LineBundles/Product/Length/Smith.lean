import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.BoundedLattices

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype ι] [Fintype κ] {S : Set Site} {X Y Z : K.Mod ι} {t : ℝ}

structure ModPair (S : Set Site) (Y Z : K.Mod ι) : Prop where
  le : Z ≤ Y
  top : Lies Sᶜ Y := by sites
  bot : Lies Sᶜ Z := by sites
  bounded : Y ≲ ball 0 := by within
  shallow : Y ≲ Z := by within

structure ModAdditive (S : Set Site) (ν : ∀ {ι : Type} [Fintype ι], K.Mod ι → K.Mod ι → ℝ) : Prop where
  countable : S.Countable
  nonneg {ι : Type} [Fintype ι] {Y Z : K.Mod ι} : ModPair S Y Z → 0 ≤ ν Y Z
  add {ι : Type} [Fintype ι] {X Y Z : K.Mod ι} : ModPair S X Y → ModPair S Y Z → ν X Y + ν Y Z = ν X Z
  iso {ι κ : Type} [Fintype ι] [Fintype κ] {Y Z Y' Z'} {F : K.Map ι κ} : ModPair S Y Z → ModPair S Y' Z' → (On Sᶜ).HasMap F → F.act (ball 0) ≲ ball 0 →
    F.act Y ⊔ Z' = Y' → Y ⊓ F.submodulePreimage Z' = Z → ν Y Z = ν Y' Z'

theorem ModPair.free (o : Lies Sᶜ X) (b : X ≲ ball 0) (p : 0 ≤ t) : ModPair S X (twist t X) := { le := twist_le X p }

private theorem linear {f : ℝ → ℝ} (add : ∀ s ≥ 0, ∀ t ≥ 0, f (s + t) = f s + f t) (n : ∀ t ≥ 0, 0 ≤ f t) (p : 0 ≤ t) : f t = t * f 1 := by
  have nat (k : ℕ) (s) (q : 0 ≤ s) : f (k * s) = k * f s := by
    induction k with
    | zero => simpa using add 0 le_rfl 0 le_rfl
    | succ k ih => push_cast; rw [add_one_mul, add _ (by positivity) _ q, ih]; ring
  have mono s t (q : 0 ≤ s) (l : s ≤ t) : f s ≤ f t := by
    have := add s q (t - s) (sub_nonneg.2 l); rw [add_sub_cancel] at this; linarith [n _ (sub_nonneg.2 l)]
  have bd (k : ℕ) : k * |f t - t * f 1| ≤ f 1 := by
    have q : 0 ≤ k * t := by positivity
    have a := Nat.floor_le q; have b := (Nat.lt_floor_add_one (k * t)).le
    have h1 := mono _ _ (Nat.cast_nonneg _) a; have h2 := mono _ _ q b
    have e := nat ⌊k * t⌋₊ 1 zero_le_one; rw [mul_one] at e
    rw [add _ (Nat.cast_nonneg _) _ zero_le_one] at h2; rw [e, nat k t p] at h1 h2
    have := n 1 zero_le_one
    rcases abs_cases (f t - t * f 1) with h | h <;> rw [h.1] <;> nlinarith
  by_contra ne
  obtain ⟨k, h⟩ := exists_lt_nsmul (abs_pos.2 (sub_ne_zero.2 ne)) (f 1)
  exact (bd k).not_gt (by simpa using h)

namespace ModAdditive
variable {ν : ∀ {ι : Type} [Fintype ι], K.Mod ι → K.Mod ι → ℝ} (h : ModAdditive S ν)
include h

theorem mat (f : Mat ι κ) {Y' Z'} (p : ModPair S Y Z) (q : ModPair S Y' Z') (a : Y.map f ⊔ Z' = Y') (b : Y ⊓ Z'.comap f = Z) : ν Y Z = ν Y' Z' :=
  h.iso p q (.ofMat f) (by rw [act_ofMat]; within) (by simpa) (by simpa [Lin.Map.submodulePreimage])

theorem free_act {F : K.Map ι κ} (f : (On Sᶜ).HasMap F) (w : F.act (ball 0) ≲ ball 0) (d : Disjoint (span X) F.ker) (o : Lies Sᶜ X) (b : X ≲ ball 0) (p : 0 ≤ t) :
    ν X (twist t X) = ν (F.act X) (twist t (F.act X)) :=
  h.iso (.free o b p) (.free (Lies.act o f) ((b.act F).trans w) p) f w (sup_eq_left.2 (twist_le _ p))
    (by rw [← act_twist, inf_preact_act (by rwa [sup_eq_left.2 (twist_le _ p)]), inf_eq_right.2 (twist_le _ p)])

theorem free_lat {A : K.Sub ι} (a : On Sᶜ A) (r : rk A = rk (span X)) (o : Lies Sᶜ X) (b : X ≲ ball 0) (p : 0 ≤ t) :
    ν (lat A) (twist t (lat A)) = ν X (twist t X) := by
  obtain ⟨⟨T, l, c, x⟩, U, l', c', y⟩ := And.intro (Lies.exists_countable o) (On.exists_countable a)
  obtain ⟨f, i, k, V, -, -, d, v⟩ := exists_act_lat_fresh (core_eq_bot b) r (c.union c') h.countable (by sites) (by sites)
  obtain ⟨e, q, j, m⟩ := exists_proj_off h.countable a
  have n : e.range = A := by simpa using congr(span $m)
  rw [h.free_act (F := f.comp e) (Class.HasMap.comp (show On Sᶜ f.graph by sites) q) (by rwa [act_comp, m, k]) ?_ (lies_lat.2 a) (lat_within_ball ..) p,
    act_comp, ← m, ← act_comp e e, j, m, k]
  rw [span_lat, ← n, disjoint_iff_inf_le]
  rintro _ ⟨u, w⟩
  obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 u
  have : e (e z) = e z := congr($j z)
  simpa [this, map_eq_zero_iff _ i.1] using w

theorem free_congr {X' : K.Mod κ} (r : rk (span X) = rk (span X')) (o : Lies Sᶜ X) (b : X ≲ ball 0) (o' : Lies Sᶜ X') (b' : X' ≲ ball 0) (p : 0 ≤ t) :
    ν X (twist t X) = ν X' (twist t X') := by
  have k {ι μ : Type} [Fintype ι] [Fintype μ] {X : K.Mod ι} (f : Mat ι μ) (i : (ker f : K.Sub ι) = ⊥) (o : Lies Sᶜ X) (b : X ≲ ball 0) :
      ∃ Y : K.Mod μ, Lies Sᶜ Y ∧ Y ≲ ball 0 ∧ rk (span Y) = rk (span X) ∧ ν X (twist t X) = ν Y (twist t Y) :=
    ⟨X.map f, by sites, by within, by simpa [i] using rk_exact f (span X),
      by simpa using h.free_act (.ofMat f) (by rw [act_ofMat]; within) (by simp_all [Lin.Map.ker]) o b p⟩
  obtain ⟨Y, y, w, s, e⟩ := k (μ := ι ⊕ κ) .inl (by ext; simp [funext_iff]) o b
  obtain ⟨Y', y', w', s', e'⟩ := k (μ := ι ⊕ κ) .inr (by ext; simp [funext_iff]) o' b'
  rw [e, e', ← h.free_lat (Lies.span y) rfl y w p, h.free_lat (Lies.span y) (by rw [s, s', r]) y' w' p]

theorem free_prod {X' : K.Mod κ} (o : Lies Sᶜ X) (b : X ≲ ball 0) (o' : Lies Sᶜ X') (b' : X' ≲ ball 0) (p : 0 ≤ t) :
    ν (X.prod X') (twist t (X.prod X')) = ν X (twist t X) + ν X' (twist t X') := by
  have l := twist_le X p
  have l' := twist_le X' p
  have u : ModPair S (X.prod X') ((twist t X).prod X') := { le := by gcongr }
  have v : ModPair S ((twist t X).prod X') ((twist t X).prod (twist t X')) := { le := by gcongr }
  rw [← h.mat .fst u (.free o b p) (by simpa), ← h.mat .snd v (.free o' b' p) (by simpa), h.add u v]
  · simp
  · ext x; have := @l' (x ∘ .inr); simp; tauto
  · ext x; have := @l (x ∘ .inl); simp; tauto

theorem free (o : Lies Sᶜ X) (b : X ≲ ball 0) (p : 0 ≤ t) : ν X (twist t X) = t * rk (span X) * ν (ball 0 : K.Mod Unit) (ball 1) := by
  have k (r : ℝ) : ∃ (n : ℕ) (G : K.Sub (Fin n)), On Sᶜ G ∧ rk G = max r 0 := by
    obtain ⟨G, -, -, -, e⟩ := (rich_top (Ω := K)).exists_between (N' := (⊥ : K.Sub (Fin ⌈r⌉₊))) (N := ⊤) (t := max r 0) trivial trivial le_top (by simp)
      (by simp [Nat.le_ceil])
    obtain ⟨g, -, o⟩ := Maass.exists_perm_off (X := (⊤ : K.Sub Unit)) h.countable (Class.top _) G
    exact ⟨_, _, o, by simpa⟩
  choose n G g r using k
  let f (r) := ν (lat (G r)) (twist t (lat (G r)))
  have e {ι : Type} [Fintype ι] {X : K.Mod ι} (o : Lies Sᶜ X) (b : X ≲ ball 0) : ν X (twist t X) = f (rk (span X)) :=
    h.free_congr (by simp [r]) o b (lies_lat.2 (g _)) (lat_within_ball ..) p
  have a := linear (f := f) (fun x u y v => by
    have := h.free_prod (lies_lat.2 (g x)) (lat_within_ball ..) (lies_lat.2 (g y)) (lat_within_ball ..) p
    rw [e (by sites) (by within)] at this
    exact (congrArg f (by simp [r, u.le, v.le])).trans this) (fun _ _ => h.nonneg (.free (lies_lat.2 (g _)) (lat_within_ball ..) p)) (rk_nonneg (span X))
  have q (s) {t} (p : 0 ≤ t) := ModPair.free (S := S) (X := (ball s : K.Mod Unit)) (lies_ball ..) (ball_within_ball ..) p
  have c := linear (f := fun t => ν (ball 0 : K.Mod Unit) (twist t (ball 0))) (fun x u y v => by
    rw [h.free_congr (X' := (ball x : K.Mod Unit)) (by simp) (lies_ball ..) .rfl (lies_ball ..) (ball_within_ball ..) v]
    simpa [add_comm x] using (h.add (by simpa using q 0 u) (q x v)).symm) (fun _ p => h.nonneg (q 0 p)) p
  rw [e (lies_ball ..) .rfl] at c
  rw [e o b, a, show f 1 = t * ν (ball 0 : K.Mod Unit) (ball 1) by simpa using c]; ring

theorem unit_nonneg : 0 ≤ ν (ball 0 : K.Mod Unit) (ball 1) := h.nonneg { le := ball_le_ball zero_le_one }

theorem le_gens (q : ModPair S Y Z) (p : 0 ≤ t) (l : twist t Y ≤ Z) : ν Y Z ≤ t * gens Y Z * ν (ball 0 : K.Mod Unit) (ball 1) := by
  have ⟨le, y, z, b, w⟩ := q
  obtain ⟨X, x, i, j, r⟩ : ∃ X, Lies Sᶜ X ∧ X ≤ Y ∧ Y ≤ Z ⊔ X ∧ rk (span X) = gens Y Z := by
    obtain ⟨X, i, j, r⟩ := exists_generators Y Z
    obtain ⟨⟨⟨T, _, c, y⟩, U, _, c', z⟩, R, e⟩ := And.intro (And.intro (Lies.exists_countable y) (Lies.exists_countable z)) (exists_image X)
    obtain ⟨g, V, f, -, -, d, o⟩ := exists_perm_fresh (c.union c') h.countable R
    have y' := Lies.fixed (Lies.inl y) f
    have z' := Lies.fixed (Lies.inr z) f
    refine ⟨move g X, ?_, y' ▸ (move g).mono i, by simpa [y', z'] using (move g).mono j, by simpa⟩
    rw [show move g X = (sub (perm g R)).relImage (ball 0) by simp [← e]]; sites
  have k := (twist_le_twist le_rfl i).trans l
  have u : ModPair S X (X ⊓ Z) := { le := inf_le_left }
  have v : ModPair S (X ⊓ Z) (twist t X) := { le := le_inf (twist_le X p) k }
  rw [← r, ← h.free x u.bounded p, ← h.add u v, h.mat 1 u q (by simpa using (sup_le i le).antisymm (j.trans (sup_comm ..).le)) (by simp)]
  exact le_add_of_nonneg_right (h.nonneg v)

theorem le_len (q : ModPair S Y Z) : ν Y Z ≤ len Y Z * ν (ball 0 : K.Mod Unit) (ball 1) := by
  have c := h.unit_nonneg
  have z := q.bot
  have k {t} (p : 0 ≤ t) (n : ℕ) (Y) (y : Lies Sᶜ Y) (b : Y ⊔ Z ≲ ball 0) (l : twist (n * t) Y ≤ Z) :
      ν (Y ⊔ Z) Z ≤ (len Y Z + t * gens Y Z) * ν (ball 0 : K.Mod Unit) (ball 1) := by
    induction n generalizing Y with
    | zero =>
      have u : ModPair S Z Z := { le := le_rfl }
      have l : Y ≤ Z := by simpa using l
      rw [sup_eq_right.2 l, len_of_le l, gens_of_le l]; linarith [h.add u u]
    | succ n k =>
      have w : Y ≲ Z := ⟨_, l⟩
      have u : ModPair S (Y ⊔ Z) (twist t Y ⊔ Z) := { le := sup_le_sup_right (twist_le Y p) Z }
      grw [← h.add u { le := le_sup_right }, k (twist t Y) (by sites) (by within) (by simpa [add_mul] using l),
        h.le_gens u p (by rw [Hom.map_sup]; exact sup_le_sup_left (twist_le Z p) _), gens_anti (Y ⊔ Z) (le_sup_right : Z ≤ twist t Y ⊔ Z), gens_sup,
        le_len_sup_twist Y Z p, len_eq_of_le_left (twist_le Y p) Z, sup_comm Z]
      exact le_of_eq (by ring)
  have i : Continuous fun t => (len Y Z + t * gens Y Z) * ν (ball 0 : K.Mod Unit) (ball 1) := by fun_prop
  refine ge_of_tendsto ((i.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := .Ioi 0) fun t (p : 0 < t) => ?_)
  obtain ⟨n, l⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually q.shallow.eventually).exists
  simpa only [sup_eq_left.2 q.le] using k p.le n Y q.top ((sup_le le_rfl q.le).trans_within q.bounded) l

theorem eq_mul (q : ModPair S Y Z) : ν Y Z = len Y Z * ν (ball 0 : K.Mod Unit) (ball 1) := by
  have ⟨le, y, z, b, w⟩ := q
  obtain ⟨t, p, l⟩ := w.exists_pos
  have u : ModPair S Z (twist t Y) := { le := l }
  have e := h.add q u
  rw [h.free y b p.le, ← len_twist_self Y p.le, ← len_add l le (within_twist ..)] at e
  linarith [h.le_len q, h.le_len u]

end ModAdditive
end SteinbergRankThree.Bundles
