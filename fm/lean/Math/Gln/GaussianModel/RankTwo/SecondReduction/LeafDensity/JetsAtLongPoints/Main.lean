import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.JetsAtLongPoints.MarkedPoints
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Mesh
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.MultiplesOfUniformiser
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.ChangeOfBasis

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset Polynomial
open Orbits (Thin mass mass_eq_sum Bounds)
open Grid (LocalRingAtPrime)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {α : Type} {x y : Slope F} {e : Qbar} {g : G}

namespace Windows

theorem toQbar_mem {a : F.I → Qbar} {z : ∀ i, LocalRingAtPrime (F.p i)} (h : ∀ᶠ i in F.𝒰, LocalRingAtPrime.toQbar _ (z i) = a i) : a ∈ F.integralSequences := Eventually.mono h fun i h => by
  obtain ⟨n, m, u, e⟩ := (z i).exists_fraction
  rw [(eq_mul_inv_iff_mul_eq₀ (a := a i) (b := intEmb n) (intEmb_ne fun e : m = 0 => u (e ▸ zero_mem _))).2 (by simpa [h] using congr(LocalRingAtPrime.toQbar _ $e))]
  exact (Far.powers_intEmb _ n).mul (Far.powers_inv_intEmb (mt (F.p i).mem_iff_dvd.2 u))

def zeta (y x : Slope F) (i : F.I) : Qbar := (x.val i - y.val i : Qbar)⁻¹

theorem toQbar_zeta (h : x.Apart y) : ∀ᶠ i in F.𝒰, LocalRingAtPrime.toQbar _ (Ring.inverse (x.num i - y.num i)) = zeta y x i ∧ (x.val i - y.val i : Qbar) ≠ 0 := by
  filter_upwards [h.isUnit, x.toQbar_num, y.toQbar_num] with i u a b
  have := congr(LocalRingAtPrime.toQbar _ $(Ring.inverse_mul_cancel _ u))
  rw [map_mul, map_sub, a, b, map_one] at this
  exact ⟨eq_inv_of_mul_eq_one_left this, right_ne_zero_of_mul_eq_one this⟩

theorem zeta_mem (h : x.Apart y) : zeta y x ∈ F.integralSequences := toQbar_mem ((toQbar_zeta h).mono fun _ => And.left)

def onLeaf (g : G) (x : Slope F) (i : F.I) : Qbar :=
  (intEmb (coord g).stretch)⁻¹ * zeta (.ofRat (rowOf g)) x i + -(intEmb (coord g 1 0) / (intEmb auxMu * intEmb (coord g 1 1)))

theorem onLeaf_eq (u : Usual g) (i) : onLeaf g x i = ((intEmb (coord g 0 0) * intEmb (coord g 1 1) - intEmb (coord g 0 1) * intEmb (coord g 1 0)) *
    zeta (.ofRat (rowOf g)) x i - intEmb (coord g 1 0) * intEmb (coord g 1 1)) / (intEmb auxMu * intEmb (coord g 1 1) ^ 2) := by
  have := intEmb_ne u.row; have := intEmb_ne auxMu_ne_zero; have := intEmb_ne ((coord g).stretch_eq_zero.not.2 u.row)
  have e := congrArg intEmb (coord g).det_mul_stretch
  simp only [← IntMat.det_eq, map_mul, map_sub, map_pow] at e
  rw [onLeaf]; field_simp; linear_combination -zeta (.ofRat (rowOf g)) x i * e

theorem onLeaf_column (u : Usual g) (k : ℕ) (i : F.I) : onLeaf g (.ofRat (columnOf g k)) i = k := by
  have a := intEmb_ne u.row; have := intEmb_ne auxMu_ne_zero
  have b := intEmb_ne (u.column k); have d := intEmb_ne (coord g).det_ne_zero
  simp only [← IntMat.det_eq, map_mul, map_sub, map_add, map_natCast] at b d
  rw [onLeaf_eq u, zeta, Slope.ofRat_val, Slope.ofRat_val, emb_columnOf, emb_rowOf, div_sub_div _ _ b a, inv_div,
    show ∀ a b c d k : Qbar, (a + k * b) * d - (c + k * d) * b = a * d - b * c by intros; ring, mul_div_cancel₀ _ d]
  field_simp; ring

theorem dir_onLeaf {A : F.Pt → F.K.Sub Unit} (h : IsKernel A) (u : Usual g) (d : x.Apart (.ofRat (rowOf g))) :
    A (F.dir g fun i => intEmb (F.p i).gen * onLeaf g x i) = A (cross (basis g) (.ofRat (rowOf g)) x) := h.dir_eq_cross u.row d <| (toQbar_zeta d).mono fun i ⟨_, n⟩ => by
  have := intEmb_ne u.row; have := intEmb_ne auxMu_ne_zero
  have b : zeta (.ofRat (rowOf g)) x i * (x.val i - intEmb (coord g 0 1) / intEmb (coord g 1 1)) = 1 := by rw [← inv_mul_cancel₀ n]; simp [zeta, emb_rowOf]
  rw [onLeaf_eq u]; field_simp at b ⊢
  linear_combination (intEmb (coord g 0 0) * intEmb (coord g 1 1) - intEmb (coord g 0 1) * intEmb (coord g 1 0)) * b

variable [Countable F.I] (P : F.Chart) {X : α → Slope F}

theorem exists_row (d : Pairwise fun j k => (X j).Apart (X k)) (h : ∀ k, (X k).Apart y) (n : e ≠ 0) (b : Qbar) :
    ∃ x : Orbits.Row α P.low, ∀ k i, x.pt k i = intEmb (F.p i.1).gen * ((e * zeta y (X k) i.1 + b) / P.c i.1) := by
  refine P.exists_rowOf (fun k i => (e * zeta y (X k) i + b) / P.c i) (fun k => mul_mem (add_mem (mul_mem (F.const_mem e) (zeta_mem (h k))) (F.const_mem b))
    (F.inv_mem P.unit)) fun j k o => eventually_and.1 ?_
  have m (k) := sub_mem (toQbar_mem (X k).toQbar_num) (toQbar_mem y.toQbar_num)
  filter_upwards [mul_mem (mul_mem (mul_mem (m j) (m k)) (zeta_mem (d o.symm))) (mul_mem (F.int_mem P.c) (F.const_mem e⁻¹)), toQbar_zeta (h j), toQbar_zeta (h k),
    toQbar_zeta (d o.symm), P.unit] with i int ⟨_, u⟩ ⟨_, v⟩ ⟨_, w⟩ c
  have c : (P.c i : Qbar) ≠ 0 := Int.cast_ne_zero.2 fun z => c (z ▸ dvd_zero _)
  have : (e * zeta y (X j) i + b) / P.c i - (e * zeta y (X k) i + b) / P.c i =
      (((X j).val i - y.val i) * ((X k).val i - y.val i) * zeta (X j) (X k) i * (P.c i * e⁻¹))⁻¹ := by simp only [zeta]; field_simp; ring
  rw [← sub_ne_zero, Pi.inv_apply, Pi.sub_apply, this, inv_inv]
  exact ⟨int, by simp [zeta, u, v, w, c, n]⟩

variable {P} {Λ : Levels W} (d : Disjoint P.low.sites Λ.sites) {π : ∀ i, LocalRingAtPrime (F.p i)} {A : F.Pt → F.K.Sub Unit} (ne : e ≠ 0)
  (prime : ∀ᶠ i in F.𝒰, LocalRingAtPrime.toQbar _ (π i) = e * intEmb (F.p i).gen / P.c i)
include ne prime

theorem window_le [Fintype α] {M n m : ℕ} [NeZero M] {κ : Type} [Finite κ] {ε a} {D : α →₀ ℝ} (k : IsKernel A) (o : ∀ z, On P.low.sitesᶜ (A z)) (u : Usual g)
    (distinct : Pairwise fun j k => (X j).Apart (X k)) (apart : ∀ k, (X k).Apart (.ofRat (rowOf g))) (p : 0 < ε) (order : ∀ k, D k = ε) (fit : mass D ≤ Nat.card κ)
    (z : 0 ≤ a) {y : Orbits.Row α P.low} (pt : ∀ k i, y.pt k i = intEmb (F.p i.1).gen * (onLeaf g (X k) i.1 / P.c i.1)) :
    (meshOf P.toPolys d π A M n ε (basis g) (fun _ : Unit => .ofRat (rowOf g)) X).window κ (Fin m) a () ≤
      (P.low.res.affine (Fin m) (e * intEmb (coord g).stretch) 0).preimage (y.window _ (fun k => A (F.dir g fun i => intEmb (F.p i).gen * onLeaf g (X k) i)) D a m) := by
  have row := intEmb_ne ((coord g).stretch_eq_zero.not.2 u.row)
  have pos : 0 ≤ D := fun k => order k ▸ p.le
  obtain ⟨x, pt'⟩ := exists_row P distinct apart ne 0
  obtain ⟨t, shift⟩ : ∃ t : Orbits.Row Unit P.low, ∀ i, t.pt () i = intEmb (F.p i.1).gen * (-(e * intEmb (coord g).stretch * (intEmb (coord g 1 0) / (intEmb auxMu * intEmb (coord g 1 1)))) / P.c i.1) :=
    (P.exists_rowOf _ (fun _ => mul_mem (F.const_mem _) (F.inv_mem P.unit)) Subsingleton.pairwise).imp fun _ h => h ()
  rw [Component.JetRanks.Mesh.window, Component.JetRanks.Disc.rel_eq _ x p order fun k => Orbits.eventually_along.2 <|
    (prime.and (toQbar_zeta (apart k))).mono fun i h => .of_forall fun _ => by rw [pt', map_mul]; erw [h.1, h.2.1]; ring]
  simp only [dir_onLeaf k u (apart _), meshOf, Nat.card_fin]
  rw [← x.window_eq pos fit (fun _ => o _) z m.cast_nonneg (by simp)]
  exact window_le_stretch (c := fun _ => e * intEmb (coord g).stretch) (fun _ => o _) pos (fun _ s => by simpa only [C_pow] using Planes.IsPoly.const (F.integral_pow (F.const_mem _) s))
    (t.pt_mem ()) (fun _ => t.small ()) (fun k => .of_forall fun i => by rw [pt, pt', shift, onLeaf]; field_simp; ring) (fun _ => F.integral_pow (F.const_mem _))
    (.of_forall fun _ => inv_mul_cancel₀ (mul_ne_zero ne row)) z m.cast_nonneg (by simp)

end Windows
open Windows

theorem hasWindows [Countable F.I] {P : F.Chart} {Λ : Levels W} (d : Disjoint P.low.sites Λ.sites) {π : ∀ i, LocalRingAtPrime (F.p i)} {A B r} {T : F.K.Sub (Unit ⊕ Unit)} (ne : e ≠ 0)
    (prime : ∀ᶠ i in F.𝒰, LocalRingAtPrime.toQbar _ (π i) = e * intEmb (F.p i).gen / P.c i) (h : P.System A B) (const : ∀ z, rk (A z) = r) (o : On P.low.sitesᶜ T)
    (k : IsKernel fun z => T.relImage (A z)) (off : ∀ z, On Λ.sitesᶜ (T.relImage (A z))) (m : ℕ) :
    HasWindows P.toPolys d π (fun z => T.relImage (A z)) (longJets P (fun z => T.relImage (A z)) e m) where
  off g := by
    have a := (P.low.on_res_oper (κ := Fin m) (κ' := Fin m) (.affine (a := e * intEmb (coord g).stretch) (fun _ => F.integral_pow (F.const_mem _)) .zero))
    have b := (Far.Chart.hasJets (h.relImage o) g).on_jets (κ := Fin m) m.cast_nonneg (by simp) fun _ => off _
    rw [Set.union_eq_right.2 d.subset_compl_right] at b
    exact (On _).relPreimage (On.mono a d.subset_compl_right) b
  near δ p := by
    classical
    obtain ⟨s, pos, near⟩ := exists_dist_window h const o m p
    refine ⟨s, fun D => ?_⟩
    filter_upwards [near D, self_mem_nhdsWithin] with ε ⟨N, near⟩ (z : 0 < ε)
    obtain ⟨e, small, near⟩ := near (Fin (⌊D / ε⌋₊ + N))
    refine ⟨e, small, fun M _ n c κ _ a late early le fit g u => le_of_le_of_eq (Weight.mono_ae _ (g := fun _ => e g) ?_) (by simp)⟩
    have few : c ≤ ⌊D / ε⌋₊ := Nat.le_floor ((le_div_iff₀ z).2 le)
    let col (k : Fin (N + (⌊D / ε⌋₊ - c))) : Slope F := .ofRat (columnOf g k)
    filter_upwards [ae_spread (insert (.ofRat (rowOf g)) (univ.image col)) c] with x spread
    obtain ⟨X, f, f', distinct, apart, random, fixed⟩ : ∃ (X : Fin (⌊D / ε⌋₊ + N) → Slope F) (f : Fin c ↪ _) (f' : Fin N ↪ _), (Pairwise fun j k => (X j).Apart (X k)) ∧
        (∀ k, (X k).Apart (.ofRat (rowOf g))) ∧ (∀ k, X (f k) = .ofNat (x k)) ∧ ∀ k, X (f' k) = .ofRat (columnOf g k) := by
      have E : Fin c ⊕ Fin (N + (⌊D / ε⌋₊ - c)) ≃ Fin (⌊D / ε⌋₊ + N) := Fintype.equivFinOfCardEq (by simp; omega)
      refine ⟨Sum.elim (.ofNat <| x ·) col ∘ E.symm, .trans .inl E.toEmbedding, (Fin.castAddEmb _).trans (.trans .inr E.toEmbedding),
        Pairwise.comp_of_injective (r := fun j k => (Sum.elim (.ofNat <| x ·) col j : Slope F).Apart (Sum.elim (.ofNat <| x ·) col k)) ?_ E.symm.injective,
        fun k => ?_, by simp, by simp [col]⟩
      · rintro (j | j) (k | k) n
        exacts [spread.distinct (by simpa using n), spread.apart _ _ (by simp), (spread.apart _ _ (by simp)).symm,
          Slope.apart_ofRat fun e => n (congrArg _ (Fin.ext (columnOf_injOn g (u.column _) (u.column _) e)))]
      · dsimp; rcases E.symm k with k | k
        exacts [spread.apart _ _ (by simp), Slope.apart_ofRat (columnOf_ne_rowOf u.row (u.column _))]
    have row : (intEmb (coord g).stretch)⁻¹ ≠ 0 := inv_ne_zero (intEmb_ne ((coord g).stretch_eq_zero.not.2 u.row))
    have off (k) := spread.apart k _ (mem_insert_self ..)
    obtain ⟨Y, pt⟩ := exists_row P distinct apart row (-(intEmb (coord g 1 0) / (intEmb auxMu * intEmb (coord g 1 1))))
    obtain ⟨y, pt'⟩ := exists_row P spread.distinct off row (-(intEmb (coord g 1 0) / (intEmb auxMu * intEmb (coord g 1 1))))
    obtain ⟨E, order⟩ : ∃ E : Fin c →₀ ℝ, ∀ k, E k = ε := ⟨Finsupp.equivFunOnFinite.symm fun _ => ε, fun _ => rfl⟩
    rw [show c * ε = mass E by simp [mass_eq_sum (subset_univ _), order]] at early le
    grw [Windows.window_le d ne prime k (h.relImage o).off u spread.distinct off z order (le.trans fit.le) (pos.le.trans late) pt', longJets, Lin.Map.excess_preimage_le₄,
      excess_le_dist₂]
    rw [← mass_embDomain f] at early le
    have thin := thin_embDomain (D := E) f (fun k => by simp [order, z.le]) z.le
    have := near g Y (fun k i => intEmb (F.p i).gen * onLeaf g (X k) i) _ f' a
      ⟨fun k => mul_mem F.gen_mem (add_mem (mul_mem (F.const_mem _) (zeta_mem (apart k))) (F.const_mem _)), fun k i => by rw [pt, onLeaf]; ring,
        fun _ => (h.relImage o).off _, thin.nonneg⟩
      (fun k => by simp only [fixed, onLeaf_column u, mul_comm]) thin le late early
    rwa [window_embDomain (y := y) (B := fun k => T.relImage (A (F.dir g fun i => intEmb (F.p i).gen * onLeaf g (.ofNat (x k)) i))) f (.refl _)
      (fun k => funext fun i => by rw [pt, pt', random]; rfl) fun k => by rw [random]; rfl, Finsupp.embDomain_refl] at this

end RankTwoForms.Integers.Dense
