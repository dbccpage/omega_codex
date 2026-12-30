import Gln.GaussianModel.Ramanujan.Tube.Components.Display
import Gln.GaussianModel.Ramanujan.Tube.Display.GrothendieckMessing
import Gln.GaussianModel.Ramanujan.Tube.Carrier

noncomputable section
namespace RamanujanBound.Tube.Setup
open Matrix RamanujanBound.Witt Leg Display TrivSqZeroExt
open scoped DualNumber
variable {𝔖 : Setup} {I : Finset 𝔖.N}

theorem Display.Crystal.off_eq {S : Type} [CommRing S] [Algebra 𝔖.k S] {J : Ideal S} {x y : 𝔖.Display S} {X Y} (c : Crystal x y X Y)
    (sq : SqZero J) (a : Tiny J X) (b : Tiny J Y) (cong : Cong J x y) (z : 0 ∉ I)
    (kU : Keeps (insert 0 I)ᶜ (down x.U).1) (kV : Keeps Iᶜ (down x.V).1)
    (eU : ∀ j ∉ insert 0 I, y.U.1 0 j = x.U.1 0 j) (eV : ∀ i ∈ I, ∀ j ∉ I, y.V.1 i j = x.V.1 i j) :
    off X Y = off (y.V * x.V⁻¹).1 (y.U * x.U⁻¹).1 := by
  obtain ⟨-, eY, eX⟩ := crystal_iff.1 c
  have kill {ι : 𝔖.F.𝔽 →+* S} {u t : Witt ι} (r : res u = 0) (m : t ∈ ideal _ J) : u * t = 0 := sq.mul_eq_zero (by simp [r]) m
  have kill' {ι : 𝔖.F.𝔽 →+* S} {u t : Witt ι} (r : res u = 0) (m : t ∈ ideal _ J) : t * u = 0 := mul_comm u t ▸ kill r m
  have iV (l) (m : l ∈ I) : res (x.V⁻¹.1 l 0) = 0 := kV.inv l (by simpa) 0 (by simpa)
  have iU (l) (m : l ∈ insert 0 I) (j) (n : j ∉ insert 0 I) : res (x.U⁻¹.1 l j) = 0 := kU.inv l (Finset.notMem_compl.2 m) j (Finset.mem_compl.2 n)
  have tX := sq.tiny_conj (T := 𝔖.firstᶜ) (𝔖.step₀ S) a
  have tY := sq.tiny_conj (T := 𝔖.first) (𝔖.step₁ S) b
  have p₀ (j) : x.push₀ X 0 j = (x.U.1 * (𝔖.step₀ S).conj 𝔖.firstᶜ X) 0 0 * x.U⁻¹.1 0 j :=
    mul_apply.trans <| Fintype.sum_eq_single (0 : 𝔖.N) fun l n => by simp [mul_apply, sq.conj_apply _ a, n]
  have p₁ (i) : x.push₁ Y i 0 = x.V.1 i 0 * ((𝔖.step₁ S).conj 𝔖.first Y * x.V⁻¹.1) 0 0 := by
    rw [push₁, mul_assoc]; exact mul_apply.trans <| Fintype.sum_eq_single (0 : 𝔖.N) fun l n => by simp [mul_apply, sq.conj_apply _ b, n]
  have zX (i) (m : i ∈ I) : X i 0 = 0 := by
    rw [eX, Matrix.add_apply, p₁, kill (kV i (by simpa) 0 (by simpa)) (tY.mul_right _ _ _), add_zero]
    exact mul_apply.trans <| Finset.sum_eq_zero fun l _ => if h : l ∈ I then kill' (iV l h) (cong.V i l) else by simp [eV i m l h]
  have zY (j) (n : j ∉ insert 0 I) : Y 0 j = 0 := by
    rw [eY, Matrix.add_apply, p₀, kill' (iU 0 (by simp) j n) (tX.mul_left _ _ _), add_zero]
    exact mul_apply.trans <| Finset.sum_eq_zero fun l _ => if h : l ∈ insert 0 I then kill' (iU l h j n) (cong.U 0 l) else by simp [eU l h]
  have u : (x.U.1 * (𝔖.step₀ S).conj 𝔖.firstᶜ X) 0 0 = 0 := mul_apply.trans <| Finset.sum_eq_zero fun l _ => by
    by_cases h : l ∈ insert 0 I
    · obtain h | h := Finset.mem_insert.1 h <;> simp [sq.conj_apply _ a, h, zX]
    · exact kill (kU 0 (by simp) l (Finset.mem_compl.2 h)) (tX l 0)
  have v : ((𝔖.step₁ S).conj 𝔖.first Y * x.V⁻¹.1) 0 0 = 0 := mul_apply.trans <| Finset.sum_eq_zero fun l _ => by
    by_cases h : l ∈ I
    · exact kill' (iV l h) (tY 0 l)
    · by_cases n : l = 0 <;> simp [sq.conj_apply _ b, h, n, zY]
  ext (i | i) <;> simp only [off, Sum.elim_inl, Sum.elim_inr]
  · rw [eX, Matrix.add_apply, p₁, v]; simp [-coe_units_inv, sub_mul]
  · rw [eY, Matrix.add_apply, p₀, u]; simp [-coe_units_inv, sub_mul, (Fin.succ_ne_zero i).symm]

theorem eq_fstHom (s : 𝔖.k[ε] →ₐ[𝔖.k] 𝔖.k) : s = fstHom .. := DualNumber.algHom_ext (apply_nil s DualNumber.isNilpotent_eps)

theorem Part.exists_tangent (P : 𝔖.Part I) {w : 𝔖.Frames I 𝔖.k} (t : 𝔖.Frames I 𝔖.k[ε]) (e : t.map (fstHom 𝔖.k 𝔖.k 𝔖.k).toRingHom = w) :
    ∃ h : 𝔖.Gauge 𝔖.k[ε], P.display t = h • (P.display w).along (-Sum.elim
      (fun i => if i.succ ∈ I then 0 else (w.A⁻¹.1 * t.A.1.map snd) i.succ 0)
      (fun i => if i.succ ∈ I then (w.B⁻¹.1 * t.B.1.map snd) 0 i.succ else 0)) := by
  let c := IsScalarTower.toAlgHom 𝔖.k 𝔖.k 𝔖.k[ε]
  let π := fstHom 𝔖.k 𝔖.k 𝔖.k
  have nil {n : 𝔖.k[ε]} (z : π n = 0) : ∀ b ∈ RingHom.ker π, n * b = 0 := fun b (m : b.fst = 0) => by ext <;> simp [m, show n.fst = 0 from z]
  have sq : SqZero (RingHom.ker π) := fun _ => nil
  rw [along, ← P.display_map]
  have red : (P.display t).map π = (P.display (w.map c.toRingHom)).map π := by rw [← P.display_map, ← P.display_map, e]; congr 1
  have cong : Cong (RingHom.ker π) (P.display (w.map c.toRingHom)) (P.display t) :=
    ⟨funext fun s => by rw [eq_fstHom s]; exact congr(($red).g (.id _ _)), tiny_of_map (𝔖.map_ι₁ π) (fun _ => id) congr(($red).U.1),
      tiny_of_map (𝔖.map_ι₀ π) (fun _ => id) congr(($red).V.1)⟩
  obtain ⟨X, Y, a, b, cr⟩ := exists_crystal sq (fun _ n => nil (apply_nil π n)) cong.g cong.U cong.V
  obtain ⟨h, eq⟩ := cr.exists_gauge sq a b
  have pow (n : ℕ) (f : 𝔖.k[ε]) : c (π f) ^ 𝔖.F.p ^ (n + 1) = f ^ 𝔖.F.p ^ (n + 1) := by
    rw [← frob_apply (ι := 𝔖.ι₀ _), ← frob_apply (ι := 𝔖.ι₀ _), ← sub_eq_zero, ← map_sub, frob_apply, pow_succ', pow_mul,
      sq.pow_p (by simp [c]), zero_pow (by simp)]
  have same {ι : 𝔖.F.𝔽 →+* 𝔖.k[ε]} {u v : Witt ι} (d : ϖ ι ∣ u) (d' : ϖ ι ∣ v) (m : u - v ∈ ideal _ (RingHom.ker π)) : u = v := by
    obtain ⟨z, e⟩ := d.sub d'
    rw [← sub_eq_zero, e, ϖ_mul_eq_zero]
    exact fun i => sq.pow_p (by simpa [e] using mem_ideal.1 m (i + 1))
  have oU (t : 𝔖.Frames I 𝔖.k[ε]) : Opp _ (down (P.display t).U).1 _ := opp_leg (keeps₀ t) (down_triangularLift (𝔖.step₁ _) t.B t.A)
  have oV (t : 𝔖.Frames I 𝔖.k[ε]) : Opp _ (down (P.display t).V).1 _ := opp_leg (keeps₁ t) (down_triangularLift (𝔖.step₀ _) t.A t.B)
  have ratio {ι κ : 𝔖.F.𝔽 →+* 𝔖.k[ε]} {n} (s : Step ι κ n) (A B : GL 𝔖.N 𝔖.k[ε]) {i j} (ne : i ≠ j) :
      ((change s A B).1 * (change s (.map c.toRingHom (.map π.toRingHom A)) (.map c.toRingHom (.map π.toRingHom B)))⁻¹.1) i j =
        .inr (-((GeneralLinearGroup.map π.toRingHom B)⁻¹.1 * B.1.map snd) i j) := by
    have : GeneralLinearGroup.map (frob ι (n + 1)) (.map c.toRingHom (.map π.toRingHom A)) = .map (frob ι (n + 1)) A :=
      Units.ext (Matrix.ext fun _ _ => pow ..)
    rw [← Units.val_mul, change, change, this, ← div_eq_mul_inv, mul_div_mul_right_eq_div, div_inv_eq_mul, ← map_inv, ← sub_zero ((B⁻¹ * _ : GL 𝔖.N 𝔖.k[ε]).1 i j),
      ← one_apply_ne ne, ← B.inv_mul, Units.val_mul]
    generalize B⁻¹ = D
    ext <;> simp [mul_apply, fst_sum, snd_sum, c, π, algebraMap_eq_inl, Finset.sum_add_distrib]
  have shift (y : 𝔖.Display 𝔖.k[ε]) {v w n n'} (e : v = w) : y.shift v n = y.shift w n' := by subst e; rfl
  refine ⟨h, eq.trans (congrArg _ (shift _ ?_))⟩
  rw [cr.off_eq sq a b cong P.zero (oU _).left (oV _).left (fun j n => same (dvd_leg (by simp) n) (dvd_leg (by simp) n) (cong.U 0 j))
    fun i m j n => same (dvd_leg m n) (dvd_leg m n) (cong.V i j)]
  have u := (oU t).mul (oU (w.map c.toRingHom)).inv
  have v := (oV t).mul (oV (w.map c.toRingHom)).inv
  rw [← Units.val_mul, ← map_inv, ← map_mul] at u v
  subst e
  ext1 (i | i) <;> by_cases m : i.succ ∈ I <;> simp only [off, Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, m, reduceIte, neg_zero]
  · exact v.zero m P.zero
  · exact (v.apply (by simp [m, P.zero])).trans (ratio _ _ _ i.succ_ne_zero)
  · exact (u.apply (by simp [m])).trans (ratio _ _ _ i.succ_ne_zero.symm)
  · exact u.zero (by simp) (by simpa)

end RamanujanBound.Tube.Setup
