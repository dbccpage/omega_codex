import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.RationalDirections
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.ExactModels
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.AdicInvariance

noncomputable section

namespace SteinbergForms.Local.Choice
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Set Theta Sections
open GaussianFoundations.Motives (Qbar)
open Fintype (card)

variable [Datum] [SteinbergRankThree.Datum] (c : Choice) {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {k : Lin} (T : Test k CM.Label Address)
  (g : (Full D)ˣ) (V : GL (Fin n) Qbar) (α : Fin n → ℚ_[ℓ]) {w ε : ℝ}

def adic (l : CM.Label) : Family K Address := Family.comap ((((CM.polarised ∅ (g * l.1) V).scale l.2).adic K c.num).comap (CM.torsion (g * l.1))) Subtype.val

theorem grows_adic (p : 0 < w) (l) : (c.adic K g V l w).Grows (card Abelian.Ix - 1) (w ^ card Abelian.Ix * (CM.polarised ∅ 1 1).size) :=
  have h := CM.size_eq (s := ∅) (g := g * l.1) (by simp) V l.2 ▸ Polarised.grows_adic _ K c.num p
  ⟨fun _ => h.anti _, fun _ => h.exc_le _⟩

theorem adic_near (e : 0 < ε) : ∀ᶠ ν in 𝓝 T.order, ∀ g V Y, dist (((T.reorder ν).config (c.adic K g V)).count Y) ((T.config (c.adic K g V)).count Y) ≤ ε :=
  (T.near_order K _ _ e).mono fun _ h g V => h fun b => c.grows_adic K g V (T.degree_pos b) _

theorem adic_equiv {b} (m : b ∈ Local.integral n) (p : 0 < w) (l) : (c.adic K g V l w).Equiv
    (((CM.polarised ∅ (g * l.1 * c.adele b) V).adic K c.num (l.2.exp * w)).comap fun a => (CM.torsion (g * l.1 * c.adele b) a.1, l.2.exp * a.2)) := by
  have away (b) : Alg.map (FullAdeleRing.away {c.𝔭.place}) (c.adele b).1 = 1 := congr($(c.away_adele b).1)
  have int {b} (m : b ∈ Local.integral n) {x : SteinbergForms.Mat ℚ_[ℓ]} (h : ∀ i j, ‖x i j‖ ≤ 1) (i j) : ‖(x * c.𝔭.full.mat (c.adele b).1) i j‖ ≤ 1 := by
    rw [adele, MonoidHom.comp_apply, Split.mat_gl, Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => (norm_mul_le_of_le (h i k) ((mem_integral.1 m).2 j k)).trans (mul_one 1).le
  have mul {b} (m : b ∈ Local.integral n) {x} (h : x ∈ CM.integers) : x * (c.adele b).1 ∈ CM.integers := by
    rw [c.integers_iff] at h ⊢; rw [map_mul, map_mul, away, mul_one]; exact ⟨h.1, int m h.2⟩
  have fin (x) : x * (c.adele b).1 ∈ CM.integers ↔ x ∈ CM.integers := ⟨fun h => by simpa using mul (inv_mem m) h, mul m⟩
  have site (a : Address) : Alg.of FullAdeleRing a.1 * (c.adele b).1 - Alg.of FullAdeleRing a.1 ∈ CM.integers := by
    obtain ⟨k, p, h⟩ := a.2
    have this (i j) : ‖c.𝔭.mat a i j‖ ≤ 1 := by
      have := (c.integers_iff.1 (CM.mem_lattice.1 h)).2 i j
      rwa [Units.val_one, mul_one, SplitPrime.split_of, map_nsmul, Matrix.smul_apply, nsmul_eq_mul, norm_mul, Padic.norm_natCast_eq_one_iff.2 p.symm, one_mul] at this
    rw [c.integers_iff, map_sub, map_sub, map_mul, map_mul, away, mul_one, sub_self, SplitPrime.split_of, sub_eq_add_neg]
    exact ⟨zero_mem _, fun i j => (IsUltrametricDist.norm_add_le_max ..).trans (max_le (int m this i j) ((norm_neg _).trans_le (this i j)))⟩
  have e := CM.polarised_mul (fun w => by rw [← c.realMat_away, away_adele]; simp) fin (g * l.1) V
  refine (((CM.polarised ∅ (g * l.1) V).adic_scale K c.num p l.2).comap fun a : Address × ℝ => (CM.torsion (g * l.1) a.1, a.2)).trans ?_
  rw [← e]
  exact Config.equiv_of_ker (funext fun a => Polarised.adic_congr _ K c.num (by positivity) _ (CM.torsion_mul fin (site a.1) (g * l.1)))

variable {K} (Y : Fin T.m → K.Sub Unit)

def farCount : ℝ := 1 - (c.tame σ).farRank (T.scale Prod.snd).split Y (fun b => c.away (g * (T.label b).1)) (fun b => c.mat (g * (T.label b).1))
  (fun b => modulus (g * (T.label b).1)) α

theorem farCount_adele (B) : c.farCount T (c.adele B) α Y = 1 - (c.tame σ).farRank (T.scale Prod.snd).split Y (fun b => c.away (T.label b).1) (fun b => B * c.mat (T.label b).1)
    (fun b => c.ratio (T.label b).1 / ‖(B * c.mat (T.label b).1).1.det‖) α := by
  simp only [farCount, ← c.ratio_div]; simp only [map_mul, away_adele, mat_adele, ratio_adele, one_mul]

variable {c g V α} in
theorem IsAlgebraicDirection.farCount_eq (d : c.IsAlgebraicDirection (V.1 0) α) (big : ∀ b, 1 ≤ modulus (g * (T.label b).1)) : c.farCount T g α Y = (T.config (c.adic K g V)).count Y := by
  let U := (T.scale Prod.snd).split
  let G (j) := g * (T.label j).1
  choose E A using fun l => exists_adapted 0 d.ne (c.mat (G l))
  choose b m e using (A · |>.1)
  let x (l) : Family K Address := ((CM.polarised ∅ (G l * c.adele (b l)) V).adic K c.num).comap (CM.torsion (G l * c.adele (b l)) ·)
  choose M level good using fun l => (c.tame σ).exists_far_level (c.away (G l)) (U.degree l) (E l) 0 (modulus_pos (G l))
  have eq (l) : (config K ((M l).mat ())).Equiv (x l (U.degree l)) := by
    have mod : modulus (G l * c.adele (b l)) = modulus (G l) := by rw [map_mul, modulus_adele, norm_det_integral (m l), inv_one, mul_one]
    obtain ⟨t, q, h⟩ := (A l).2
    exact c.equiv_far K (o := 0) (G := G l * c.adele (b l)) (U.degree_pos l) ((big l).trans mod.ge) (by rw [map_mul, away_adele, mul_one])
      (show c.mat _ = _ by rw [map_mul, mat_adele, e]) (by convert d.smul (inv_ne_zero q); ext; simp [h, q]) (level l)
      (s := fun j : Address × ℝ => j.1) (·.1.2) (le_max_left ..) fun j D => by rw [mod]; exact (good l D).reads j
  have far : Model.IsFar (T := U) (g := (c.away <| G ·)) M _ _ α :=
    ⟨big, 0, E, A, (eventually_all.2 fun j => eventually_ge_atTop _).mono fun C l D j => (good j D).mono (l j) le_rfl⟩
  have t : Tendsto (fun ν => ((U.reorder ν).config x).count Y) (𝓝 U.order) (𝓝 ((U.config x).count Y)) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e =>
    (U.near_order K _ _ e).mono fun _ h => h (x := x) (fun l =>
      have h := (CM.polarised ∅ (G l * c.adele (b l)) V).grows_adic K c.num (U.degree_pos l); ⟨fun _ => h.anti _, fun _ => h.exc_le _⟩) Y
  refine (tendsto_nhds_unique ((far.tendsto d.ne Y).congr fun η => ?_)
    (t.comp ((Continuous.tendsto' (f := fun η a => U.order a - η) (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds))).trans ?_
  · exact ((config_tensor (K := K) fun j a => ((good j 0).reads (U.site a, U.order a - η)).int).trans
      (.tensor fun j => (eq j).comap fun a => (U.site a, U.order a - η))) (fun a => (T.factor a, a)) Y
  exact (Config.Equiv.tensor (fun j => c.adic_equiv K g V (m j) (T.degree_pos j) (T.label j)) (fun a => (T.factor a, T.site a, T.order a)) Y).symm

theorem eventually_big (T : Test k CM.Label Address) : ∀ᶠ t in atTop, ∀ g : (Full D)ˣ, modulus g = t → ∀ b, 1 ≤ modulus (g * (T.label b).1) :=
  (eventually_all.2 fun b => (tendsto_id.atTop_mul_const (modulus_pos (T.label b).1)).eventually_ge_atTop 1).mono fun _ h _ e => by simpa [e] using h

end SteinbergForms.Local.Choice
