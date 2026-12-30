import Gln.GaussianModel.Foundations.CodesAndCurves.Divisors.Refinement

noncomputable section
namespace SteinbergRankThree.Constants.Twists
open GaussianFoundations Lin.Sub Sheaf Filter MeasureTheory Places Parts
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι}

variable (L) in
def functions : Submodule ℝ (L.Place → ℝ) where
  carrier := {J | ∀ t : ℝ, Good (t • J)}
  zero_mem' t := by simpa using Good.zero
  add_mem' h k t := by simpa using (h t).add (k t)
  smul_mem' c _ h t := by simpa [mul_smul] using h (t * c)

theorem good (J : functions L) : Good J.1 := by simpa using J.2 1

variable (L) in
def allDivisors : Divisors where
  P := L.Place
  group := functions L
  sup_mem {J J'} h k t := by
    obtain p | p := le_total 0 t
    · exact ((h t).sup (k t)).congr (.of_forall fun v => (mul_max_of_nonneg _ _ p).symm)
    · exact ((h t).inf (k t)).congr (.of_forall fun v => ((antitone_mul_left p).map_max).symm)
  degree := ⟨⟨fun J => ∫ v, J.1 v, fun J J' => integral_add (good J).integrable (good J').integrable⟩, fun c J => integral_const_mul c J.1⟩
  degree_nonneg _ h := integral_nonneg h

variable (D : ι → functions L) (E : κ → functions L)

omit [Finite ι] in
private theorem goods (i) : Good (D i).1 := good _

def twistVol : L.Sub ι → ℝ := (Parts.exists_continuous (goods D)).choose

@[fun_prop] theorem continuous_twistVol : Continuous (twistVol D) := (Parts.exists_continuous (goods D)).choose_spec.1

variable {D} in
theorem twistVol_eq {J : ι → L.Place → ℝ} (e : ∀ i, (D i).1 = J i) (x : Bdl X) : twistVol D X = twistDeg J X + ht X :=
  funext e ▸ (Parts.exists_continuous (goods D)).choose_spec.2 X x

theorem twistVol_sub (x : Bdl X) : twistVol D X - ht X = twistDeg (fun i => (D i).1) X := sub_eq_of_eq_add (twistVol_eq (fun _ => rfl) x)

theorem twistVol_add (E : functions L) : ∀ X, twistVol (fun i => D i + E) X = twistVol D X + rk X * ∫ v, E.1 v := eq_of_eq_on_bundle₂ fun X x => by
  rw [twistVol_eq (J := fun i => (D i).1 + E.1) (fun _ => rfl) x, twistDeg_add (goods D) (good E) x, ← twistVol_sub D x]; ring

theorem twistVol_prod (X : L.Sub ι) (Y : L.Sub κ) : twistVol (Sum.elim D E) (X.prod Y) = twistVol D X + twistVol E Y := by
  revert X; refine eq_of_eq_on_bundle₂ (fun X x => ?_) (by unfold Lin.Sub.prod; fun_prop)
  revert Y; refine eq_of_eq_on_bundle₂ (fun Y y => ?_) (by unfold Lin.Sub.prod; fun_prop)
  rw [twistVol_eq (J := Sum.elim (fun i => (D i).1) fun k => (E k).1) (by simp) (Bdl.prod x y), twistDeg_prod (goods D) (goods E) x y,
    ← twistVol_sub D x, ← twistVol_sub E y, Degrees.ht_prod x y]; ring

theorem twistVol_tens {Z : L.Sub (ι × κ)} (z : Bdl Z) : twistVol (fun p => D p.1 + E p.2) Z - ht Z = twistDeg (fun p => (D p.1).1 + (E p.2).1) Z :=
  twistVol_sub _ z

theorem twistVol_exact {f : Mat ι κ} (h : f.Integral D E) (x : Bdl X) :
    twistVol D X - ht X ≤ (twistVol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (twistVol E (X.map f) - ht (X.map f)) := by
  classical
  rw [twistVol_sub D x, twistVol_sub D (by in_class), twistVol_sub E (by in_class)]
  refine twistDeg_exact (goods D) (goods E) (fun i k z => .of_forall <| show D i ≤ E k from by_contra fun l => z ?_) x
  simpa [Mat.app_single] using h k (Pi.single i 1) fun j e => Pi.single_eq_of_ne (by rintro rfl; exact l e) _

theorem twistVol_diagonal (D E : functions L) :
    twistVol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = ∫ v, (D.1 ⊓ E.1) v := by
  rw [twistVol_eq (J := Sum.elim (fun _ => D.1) fun _ => E.1) (by simp) (by in_class), twistDeg_diagonal (good D) (good E),
    (Neutral.comap Neutral.bot).2, add_zero]

def Twisted (L : Lin) : Lin := L

instance : Tensor (Twisted L) := (inferInstance : Tensor L)

instance : Degrees (Twisted L) where
  divisors := allDivisors L
  Bdl := Bdl (L := L)
  ht := ht (L := L)
  vol := twistVol (L := L)
  dense := Degrees.dense (L := L)
  closed := Degrees.closed (L := L)
  ht_nonneg := Degrees.ht_nonneg (L := L)
  ht_top := Degrees.ht_top (L := L)
  ht_prod := Degrees.ht_prod (L := L)
  continuous_vol := continuous_twistVol (L := L)
  vol_zero {ι} _ := show ∀ X : L.Sub ι, twistVol (fun _ => 0) X = 0 from eq_of_eq_on_bundle₂ fun X x => by simp [twistVol_eq (fun _ => rfl) x, twistDeg_zero x]
  vol_bot D := (twistVol_eq (L := L) (D := D) (fun _ => rfl) Bdl.bot).trans (by rw [twistDeg_bot (goods D)]; simp)
  vol_add := twistVol_add (L := L)
  vol_prod := twistVol_prod (L := L)
  vol_diagonal := twistVol_diagonal (L := L)
  exact := twistVol_exact (L := L) _ _

instance : Invariant (Twisted L) where
  bdl_perm := Invariant.bdl_perm (L := L)
  ht_perm := Invariant.ht_perm (L := L)
  vol_perm {ι} _ g (D : ι → functions L) := show ∀ X : L.Sub ι, twistVol D (perm g X) = twistVol D X from eq_of_eq_on_bundle₂ fun X x => by
    rw [twistVol_eq (fun _ => rfl) x, twistVol_eq (fun _ => rfl) (Invariant.bdl_perm g x), twistDeg_perm (goods D) g x, Invariant.ht_perm g x]

instance : World (Twisted L) where
  complete := Complete.complete (L := L)
  exists_packing := World.exists_packing (L := L)
  deg_tens {ι κ} _ _ (D : ι → functions L) (E : κ → functions L) S (X : L.Sub ι) (Y : L.Sub κ) o p (x : Bdl X) (y : Bdl Y) := by
    have := twistDeg_tens (goods D) (goods E) o p x y
    rw [← twistVol_tens D E (Bdl.tens x y), ← twistVol_sub D x, ← twistVol_sub E y] at this; exact this
  slopes_tens {ι κ} _ _ (D : ι → functions L) (E : κ → functions L) S (X' X : L.Sub ι) (Y' Y : L.Sub κ) o' o p' p
      (x' : Bdl X') (x : Bdl X) (y' : Bdl Y') (y : Bdl Y) l k := by
    refine ⟨?_, fun a b s t (Z : L.Sub _) (z : Bdl Z) lo hi => ?_⟩
    · have := twistDeg_sup (goods D) (goods E) o' o p' p x' x y' y l k
      iterate 4 rw [← twistVol_tens D E (by in_class)] at this
      exact this
    have := twistDeg_slopes (goods D) (goods E) o' o p' p x' x y' y l k (a := a) (b := b)
      (fun Z z => by rw [← twistVol_sub D z, ← twistVol_sub D x']; exact s Z z)
      (fun Z z => by rw [← twistVol_sub E z, ← twistVol_sub E y']; exact t Z z) z lo hi
    rw [← twistVol_tens D E z, ← twistVol_tens D E (by in_class)] at this; exact this

theorem lenAt_twisted {J : functions L} (p : 0 ≤ J.1) (f : Mat ι κ) (x : Bdl X) : lenAt (L := Twisted L) J f X = lenMod J.1 ((sheaf X).map f) :=
  neg_eq_iff_eq_neg.2 <| (twistVol_eq (L := L) (D := Sum.elim (fun _ : ι => 0) fun _ : κ => -J) (J := Sum.elim (fun _ => 0) fun _ => -J.1)
    (by simp) (Bdl.map (f := .pair 1 f) x)).trans <| by
      rw [twistDeg_graph f (good J) p x, ← height_sheaf (Bdl.map x), sheaf_graph f x, height_graph, height_sheaf x]; ring

theorem exists_primes {P : Type} [Countable P] {J : P → L.Place → ℝ} (h : ∀ p, J p ∈ functions L) (pos : ∀ p, ∀ᵐ v, 0 ≤ J p v)
    (one : ∀ p, ∫ v, J p v = 1) (disjoint : Pairwise fun p q => ∀ᵐ v, J p v = 0 ∨ J q v = 0) :
    ∃ D : PrimeDivisors (Twisted L) P, ∀ p, ∀ t ≥ (0 : ℝ), ∀ (f : Mat ι κ) (X : L.Sub ι), Bdl X →
      lenAt (L := Twisted L) (t • D.div p) f X = lenMod (t • J p) ((sheaf X).map f) := by
  classical
  let S := {v | ∀ p, 0 ≤ J p v ∧ ∀ q, p ≠ q → J p v = 0 ∨ J q v = 0}
  have s : ∀ᵐ v, v ∈ S := ae_all_iff.2 fun p => (pos p).and (ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun n => disjoint n)
  have e (p) (t : ℝ) : ∀ᵐ v, (t • J p) v = (t • S.indicator (J p)) v := s.mono fun v m => by simp [Set.indicator_of_mem m]
  let D (p) : functions L := ⟨S.indicator (J p), fun t => (h p t).congr (e p t)⟩
  have n (p) : 0 ≤ (D p).1 := Set.indicator_nonneg fun v m => (m p).1
  refine ⟨⟨D, n, fun p => (integral_congr_ae (s.mono fun v m => Set.indicator_of_mem m (J p))).trans (one p), fun {p q} d => ?_⟩,
    fun p t l f X x => (lenAt_twisted (J := t • D p) (smul_nonneg l (n p)) f x).trans (lenMod_congr (e p t) _).symm⟩
  refine Subtype.ext <| funext fun (v : L.Place) => show min (S.indicator (J p) v) (S.indicator (J q) v) = 0 from ?_
  by_cases m : v ∈ S
  · obtain z | z := (m p).2 q d <;> simp [Set.indicator_of_mem m, z, (m _).1]
  · simp [Set.indicator_of_notMem m]

end SteinbergRankThree.Constants.Twists
