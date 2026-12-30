import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Colouring
import Gln.GaussianModel.Foundations.Theta.Marks.Weyl
import Gln.GaussianModel.Foundations.Motives.Readings.Values.DigitLists

noncomputable section
namespace RankTwoForms.Planes.Marks
open GaussianFoundations Matrix Filter Topology Finset
open Letters (Place Foreign)
open GaussianFoundations.Motives.Readings.Values
open GaussianFoundations.Theta.Marks (list digit eventually_list eventually_uniform)
open scoped Classical BigOperators
variable {n : Ideal FldInt} {κ ι : Type} {T : ℕ}

scoped instance : TopologicalSpace (Letters.Residue n) := ⊥
scoped instance : DiscreteTopology (Letters.Residue n) := ⟨rfl⟩

def chars (n) : AddSubmonoid (Place n →+ UnitAddCircle) := ⟨⟨{ψ | Continuous ψ}, Continuous.add⟩, continuous_const⟩

theorem chars_sep [NeZero n] (z : Place n) (h : z ≠ 0) : ∃ ψ ∈ chars n, ψ z ≠ 0 := by
  obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 h)
  · obtain ⟨f, e⟩ := SeparatingDual.exists_eq_one (R := ℝ) (x := z.1) h
    refine ⟨.mk' (fun u => (f u.1 / 2 : ℝ)) (by simp [add_div]), (AddCircle.continuous_mk' 1).comp (by fun_prop), ?_⟩
    simp only [AddMonoidHom.mk'_apply, e, ne_eq]
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico] <;> norm_num
  obtain ⟨I, _, m, big, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (Letters.Colour n)
  obtain ⟨i, h⟩ := DFunLike.ne_iff.1 (e.map_ne_zero_iff.2 h)
  have := NeZero.of_gt (big i)
  exact ⟨.mk' (fun u => ZMod.toAddCircle (e u.2 i)) (by simp), (continuous_of_discreteTopology (f := fun c => ZMod.toAddCircle (e c i))).snd', by simpa⟩

def Good (T : ℕ) (S : Finset (chars n × ℕ)) (w : κ → Place n) : Prop :=
  ∃ g : (S → Bool) → κ → ZMod (2 ^ T), Uniform g ∧ ∀ ω j, dist ((list S ω).1 (w j)) (ZMod.toAddCircle (g ω j)) ≤ 2 / (2 ^ T : ℕ)

theorem exists_relations (T : ℕ) (κ : Type) [Fintype κ] : ∃ D : ℕ, ∀ {n} [NeZero n] {X : Type} [TopologicalSpace X] {W : Set X} {w : X → κ → Place n}, IsCompact W →
    Continuous w → (∀ x ∈ W, ∀ h : κ → ℤ, (∀ j, |h j| ≤ D) → ∑ j, h j • w x j = 0 → h = 0) → ∀ᶠ S in atTop, ∀ x ∈ W, Good T S (w x) := by
  let φ (p : Σ n, Finset (chars n × ℕ) × (κ → Place n)) (ω : p.2.1 → Bool) j := (list p.2.1 ω).1 (p.2.2 j)
  let l (h : {h : κ → ℤ // h ≠ 0}) := comap (fun p => 𝔼 ω, UnitAddTorus.mFourier h.1 (φ p ω)) (𝓝 0)
  obtain ⟨H, good⟩ := (mem_iInf_finite _).1 <| eventually_inf_principal.1 <| eventually_uniform (2 ^ T) (φ := φ)
    (l := iInf l ⊓ 𝓟 {p | T * Fintype.card κ ≤ #p.2.1}) (fun h n => tendsto_inf_left (tendsto_iInf' ⟨h, n⟩ tendsto_comap))
    (eventually_inf_principal.2 (.of_forall fun p h => by simpa [← pow_mul] using pow_dvd_pow 2 h))
  obtain ⟨D, short⟩ := (H.eventually_all.2 fun h _ => eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop |h.1 j|).exists
  refine ⟨D, fun {n _ X _ W w} c cw free => ?_⟩
  have le : Tendsto (fun p => ⟨n, p.1, w p.2⟩) (atTop ×ˢ 𝓟 W) (⨅ h ∈ H, l h) := le_iInf₂ fun h i => tendsto_comap_iff.2 <|
    Metric.tendsto_nhds.2 fun δ p => eventually_prod_principal_iff.2 <| by
    filter_upwards [eventually_list (Ψ := chars n) (fun _ => id) chars_sep (c.image (f := fun x => ∑ j, h.1 j • w x j) (by fun_prop))
      (fun ⟨x, k, e⟩ => h.2 (free x k _ (short h i) e)) p] with S k x i
    rw [dist_zero_right, Function.comp_apply]; convert k _ ⟨x, i, rfl⟩ with ω
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    induction (univ : Finset κ) using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => rw [sum_cons, prod_cons, h, map_add, map_zsmul]; simp [φ, AddCircle.toCircle_add]
  filter_upwards [eventually_prod_principal_iff.1 (le good), tendsto_card_atTop_atTop.eventually_ge_atTop (T * Fintype.card κ)] with S h big x i
  obtain ⟨g, ⟨M, e, k⟩, d⟩ := h x i big
  have := Finite.of_equiv _ e
  have := Finite.prod_right (κ → ZMod (2 ^ T)) (β := M)
  have : Nonempty M := ⟨(e default).2⟩
  exact ⟨g, funext k ▸ Uniform.fst.comp (.equiv e), d⟩

abbrev Axis := Fin 2 × Fin fldDeg

def coords (a : Fin 2 → FldInt) (j : Axis) : ℤ := intBasis.repr (a j.1) j.2

theorem coords_bijective : coords.Bijective :=
  ((Equiv.piCongrRight fun _ => intBasis.equivFun.toEquiv).trans (Equiv.curry ..).symm).bijective

def placeHom (Z : Matrix (Fin 2) (Fin 2) Arch) (k : Letters.Level n) : (Fin 2 → FldInt) →+ Place n := .mk' (Letters.place Z k) fun a b => by
  simp only [Letters.place, Prod.mk_add_mk, ← mulVec_add]; congr 2 <;> ext1 <;> simp

def basis (Z : Matrix (Fin 2) (Fin 2) Arch) (k : Letters.Level n) (j : Axis) : Place n := placeHom Z k (Pi.single j.1 (intBasis j.2))

theorem smul_basis (Z) (k : Letters.Level n) (m : ℤ) (j) : m • basis Z k j = placeHom Z k (Pi.single j.1 (m • intBasis j.2)) := by
  rw [basis, Pi.single_smul, map_zsmul]

theorem sum_basis (Z) (k : Letters.Level n) (a) : ∑ j, coords a j • basis Z k j = Letters.place Z k a := by
  simp only [smul_basis, ← map_sum]
  refine congrArg (placeHom Z k) (funext fun j => ?_)
  simp only [Finset.sum_apply, Fintype.sum_prod_type_right, coords, Fintype.sum_pi_single, intBasis.sum_repr]

@[fun_prop] theorem continuous_place (k : Letters.Level n) (a) : Continuous (Letters.place · k a) :=
  (continuous_id.matrix_mulVec continuous_const).prodMk continuous_const

structure Affine (T : ℕ) (n : Ideal FldInt) where
  φ : (ℕ → Fin 2) → ZMod (2 ^ T)
  ψ : (ℕ → Fin 2) → Place n →+ UnitAddCircle
  ϱ : ℝ
  pos : 0 < ϱ
  near {u u' : Place n} : u.2 = u'.2 → dist u.1 u'.1 ≤ ϱ → ∀ x, dist (ψ x u) (ψ x u') ≤ 1 / (2 ^ T : ℕ)

def Affine.q (A : Affine T n) (u x) := A.φ x + digit _ (A.ψ x u)

structure Affine.Fits (A : Affine T n) (w : κ → Place n) (g : (ℕ → Fin 2) → κ → ZMod (2 ^ T)) : Prop where
  samples (u) : Samples fun x => (A.q u x, g x)
  near (x j) : dist (A.ψ x (w j)) (ZMod.toAddCircle (g x j)) ≤ 2 / (2 ^ T : ℕ)

theorem Affine.Fits.comp [Finite ι] [Finite κ] {A : Affine T n} {w g} (h : A.Fits w g) {e : ι → κ} (i : e.Injective) : A.Fits (w <| e ·) fun x j => g x (e j) :=
  ⟨fun u => (h.samples u).comp (.prod (.equiv (.refl _)) (.restrict i)), fun _ _ => h.near ..⟩

theorem exists_affine (T) (S : Finset (chars n × ℕ)) : ∃ A : Affine T n, ∀ {κ : Type} [Finite κ] {w : κ → _}, Good T S w → ∃ g, A.Fits w g := by
  obtain ⟨π, hπ, -⟩ := exists_samples (I := ℕ) (A := Fin 2) (Ω := ZMod (2 ^ T) × (S → Bool)) (n := T + #S) (by simp [pow_add]) ∅
  obtain ⟨ϱ, p, cont⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 fun ω => ((Continuous.comp (list S ω).2
    (.prodMk_left 0)).norm.tendsto' 0 0 (by simp [Prod.mk_zero_zero])).eventually_le_const (show (0 : ℝ) < 1 / (2 ^ T : ℕ) by positivity))
  refine ⟨⟨fun x => (π x).1, fun x => list S (π x).2, ϱ, p, fun {u u'} e h x => ?_⟩, fun ⟨g, u, d⟩ => ⟨fun x => g (π x).2, fun v => ?_, fun _ => d _⟩⟩
  · rw [dist_eq_norm, ← map_sub, Prod.sub_def, e, sub_self]; exact cont (by simpa [← dist_eq_norm]) _
  · exact (hπ.comp (.equiv (.prodCongrLeft fun ω => .addRight (digit _ ((list S ω).1 v))))).comp (.prod (.equiv (.refl _)) u)

theorem exists_fits (T) : ∃ D, ∀ η > 0, ∀ (n : Ideal FldInt) [NeZero n], ∀ K : Set (Matrix (Fin 2) (Fin 2) Arch), IsCompact K → (∀ Z ∈ K, IsUnit Z.det) →
    ∃ A : Affine T n, A.Fits ![] (fun _ => ![]) ∧ (∀ Z ∈ K, ∀ k, ∃ g, A.Fits (basis Z k) g) ∧
      ∀ Z ∈ K, ∀ Z' ∈ K, ∀ k k', Foreign D η Z Z' k k' → ∃ j g, A.Fits (Option.elim' (basis Z' k' j) (basis Z k)) g := by
  obtain ⟨_, two⟩ := exists_relations T Axis
  obtain ⟨D, three⟩ := exists_relations T (Option Axis)
  refine ⟨D, fun η pη n _ K c d => ?_⟩
  have free {Z} (i : Z ∈ K) {k : Letters.Level n} {h : _ → ℤ} (e : ∑ j, h j • basis Z k j = 0) : h = 0 := funext fun j => by
    obtain ⟨a, rfl⟩ := coords_bijective.2 h
    rw [sum_basis] at e
    have := congrFun (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det Z).2 (d Z i)) (a₁ := fun j => toArch (a j : Fld)) ((congrArg Prod.fst e).trans (mulVec_zero Z).symm)) j.1
    simp [coords, show a j.1 = 0 by simpa using this]
  replace two (k : Letters.Level n) := two (w := (basis · k)) c (continuous_pi fun _ => continuous_place k _) fun Z i h _ => free i
  replace three (k k' : Letters.Level n) (j : Axis) := three (w := fun Z : _ × _ => Option.elim' (basis Z.2 k' j) (basis Z.1 k))
    ((c.prod c).inter_right (t := {Z | ∀ m ∈ Icc (1 : ℤ) D, ∀ a, (Letters.place 0 k a).2 = (Letters.place 0 k' (Pi.single j.1 (m • intBasis j.2))).2 →
      η ≤ dist (Letters.place Z.1 k a).1 (Letters.place Z.2 k' (Pi.single j.1 (m • intBasis j.2))).1}) (by
      simp only [Set.ofPred_forall]; iterate 4 refine isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const (.dist (continuous_place ..).fst'.fst (continuous_place ..).snd'.fst)))
    (continuous_pi (Option.rec (continuous_place ..).snd' fun _ => (continuous_place ..).fst')) fun Z ⟨i, far⟩ h b e => by
      wlog l : h none ≤ 0 generalizing h
      · exact neg_eq_zero.1 (this (-h) (by simpa using b) (by simp only [Pi.neg_apply, neg_smul, sum_neg_distrib, e, neg_zero]) (by simp; lia))
      simp only [Fintype.sum_option, Option.elim'] at e
      obtain z | z := l.eq_or_lt
      · exact funext (Option.rec z (congrFun (free i.1 (k := k) (by rwa [z, zero_smul, zero_add] at e))))
      obtain ⟨a, ha⟩ := coords_bijective.2 (h <| some ·)
      replace e : Letters.place Z.1 k a = Letters.place Z.2 k' (Pi.single j.1 (-h none • intBasis j.2)) := by
        rw [← sum_basis, ha, eq_neg_of_add_eq_zero_right e, ← neg_smul]; exact smul_basis ..
      have := far (-h none) (mem_Icc.2 ⟨by lia, (neg_le_abs _).trans (b _)⟩) _ (congrArg Prod.snd e :)
      rw [e, dist_self] at this; exact (pη.not_ge this).elim
  obtain ⟨S, two, three⟩ := ((eventually_all.2 two).and (eventually_all.2 fun k => eventually_all.2 fun k' => eventually_all.2 (three k k'))).exists
  obtain ⟨A, h⟩ := exists_affine T S
  obtain ⟨g, zero⟩ := h (w := ![]) ⟨default, .of_fibre (by simp [eq_iff_true_of_subsingleton]), by simp⟩
  exact ⟨A, by convert zero, fun Z i k => h (two k Z i), fun Z i Z' i' k k' ⟨j, l, far⟩ => ⟨(j, l), h (three k k' (j, l) (Z, Z') ⟨⟨i, i'⟩, far⟩)⟩⟩

end RankTwoForms.Planes.Marks
