import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.UnitValue

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (unit unit_mem)

variable {F P : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {D : P → ℝ} {φ : X.E n₀}

theorem smul_mem_wideSec (c : Grand.Limit.IsConvex D) (g : 𝔖) {y} (m : y ∈ Y.wideSec D) : g • y ∈ Y.wideSec D := by
  obtain ⟨y, rfl, t⟩ := (mem_wideSec c).1 m
  rw [(Y.hasBasis_nearby D).tendsto_right_iff] at t
  exact (mem_wideSec c).2 ⟨_, (smul_mk₃ g y).symm, (Y.hasBasis_nearby D).tendsto_right_iff.2 fun ε p => (t ε p).mono fun q ⟨τ, a, β, b, k⟩ =>
    ⟨_, Y.hasSwaps.copy g a, _, Y.hasSwaps.copy g b, by simpa only [Pi.smul_apply, fn_smul, ← smul_mul', ← smul_sub, Laurent.rank_smul] using k⟩⟩

theorem inv_mem_wideSec {y : Y.flat.Fnˣ} (m : y.1 ∈ Y.wideSec (X.val n₀ · φ)) : y⁻¹.1 ∈ Y.wideSec (X.val n₀ · (-φ)) := by
  have one (φ : X.E n₀) : Y.steady (unit Y (-φ)) * Y.steady (unit Y φ) = 1 := by rw [← map_mul, ← Subring.coe_mul, ← Products.Lat.unit_add]; simp
  have zero : Grand.Limit.IsConvex (0 : P → ℝ) := Divisors.unit_mem (zero_mem _)
  have x := steady_mem (unit_mem Y (φ := -φ) fun _ => le_rfl)
  obtain ⟨⟨s, e, t⟩, r, k⟩ := And.intro ((mem_wideSec zero).1 (wideSec_mono (fun _ => by simp) (Y.wide.mul m x))) (mk₃_surjective (Y.steady (unit Y φ) * y⁻¹.1))
  have := Y.wide.mul x ((mem_wideSec zero).2 ⟨r, k, nearby_inv t ((mk₃_eq_iff (a := s * r) (b := 1)).1 (by
    rw [RingHom.map_mul, RingHom.map_one, e, k, mul_assoc, ← mul_assoc (Y.steady _), one, one_mul, y.mul_inv]))⟩)
  rwa [← mul_assoc, one, one_mul, add_zero] at this

variable [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {x z : Up F} {u : ℝ × ℝ}

theorem NearSectionPair.IsMonomial.jets (m : T.IsMonomial φ x) {R : T.Trivial L} (h : T.IsEven L) (big : 0 < X.vol (T.deg 1)) (le : ∀ p, X.val n₀ p φ ≤ (T.deg u).1 p)
    (j : R.Jets u (Free.act L · · (Y.steady (unit Y φ))) z) :
    ∃ y : Y.flat.Fnˣ, y.1 = up T.ι z ∧ y.1 ∈ Y.wideSec (X.val n₀ · φ) ∧ y⁻¹.1 ∈ Y.wideSec (X.val n₀ · (-φ)) := by
  obtain ⟨g, e⟩ := exists_move_eq T.free x
  obtain ⟨w, same⟩ : ∃ w : Y.flat.Fnˣ, w.1 = up T.ι (QuaternionForms.move T.free x) := (m.isUnit.map (moveHom T.free)).map (up T.ι)
  have mem : w.1 ∈ Y.wideSec (X.val n₀ · φ) := by rw [same, e, map_smul]; exact smul_mem_wideSec (Divisors.unit_mem (X.unit n₀ φ)) g m.mem
  have off : Lies T.reservedᶜ w.1 := same ▸ (up T.ι).lies_iff.2 (lies_off T.off_free x)
  have fixed : Lies T.reservedᶜ (Y.steady (unit Y φ)) := .of_fixed fun g => by rw [steady_apply, ← seq_smul]; exact congrArg _ (funext fun _ => smul_center ..)
  have far := (lying Y.flat.Fn _).mul_mem (off.of fun g e => w.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul', w.mul_inv, smul_one])) fixed
  have narrow : w⁻¹.1 * Y.steady (unit Y φ) ∈ Y.wideSec (T.deg 0) := wideSec_mono (fun _ => by simp) (Y.wide.mul (inv_mem_wideSec mem) (steady_mem (unit_mem Y (φ := φ) fun _ => le_rfl)))
  obtain ⟨ν, k⟩ : ∃ ν, R.Jets 0 (Free.act L · · (w⁻¹.1 * Y.steady (unit Y φ))) ν := by
    obtain ⟨s, on, eq⟩ := exists_rep (F := Y.Fn) T.off_free.subset_compl_right far
    obtain ⟨r, same, t⟩ := (mem_wideSec (T.isConvex le_rfl)).1 narrow
    rw [← eq] at narrow same ⊢
    refine R.jets_near le_rfl narrow (fun ε p => ((nearby_congr t (mk₃_eq_iff.1 same)).eventually (Y.nearby_cleared (T.isConvex le_rfl) (T.isConvex (v := (ε, ε)) ⟨p.le, p.le⟩) ?_ p)).mono
      fun _ h => by rwa [Set.range_const, map_add]) on
    rw [show (ε, ε) = ε • (1 : ℝ × ℝ) by ext <;> simp, map_smul, Submodule.coe_smul, X.vol_smul (T.isConvex zero_le_one) p.le]; positivity
  obtain ⟨D, l⟩ : ∃ D : ℝ, u ≤ (D, D) := exists_ge_ge u.1 u.2
  have pos : 0 ≤ D := j.1.1.trans l.1
  have wide := steady_mem (unit_mem Y le)
  have one := (Trivial.Jets.standard (D := 0) h k narrow far).raise le_rfl pos
  have two := Trivial.Jets.standard (D := D) (z := z) h (by
    have := ((R.jets_one (sub_nonneg.2 l)).mul j).congr (f' := (Free.act L · · (Y.steady (unit Y φ)))) fun v _ => LinearMap.ext fun y =>
      (Free.act_act L (by rwa [add_sub_cancel_left]) (NearSectionPair.one_mem (by rw [← map_add]; exact T.mono (by simpa))) y).trans (by rw [one_mul])
    rwa [add_sub_cancel, one_mul] at this) (wideSec_mono (T.mono l) wide) fixed
  obtain rfl := one.mul_eq two pos m.mirrored (lies_off T.off_free x) (same ▸ w.mul_inv_cancel_left _)
  obtain ⟨y, e⟩ : ∃ y : Y.flat.Fnˣ, y.1 = up T.ι ν := (isUnit_iff_rank.2 <| (Laurent.rank_le_one _).antisymm <|
    (isUnit_iff_rank.1 (w⁻¹.isUnit.mul (((IsUnit.of_mul_eq_one (a := unit Y φ) (unit Y (-φ)) (by simp [← Products.Lat.unit_add])).map (Subring.subtype _)).map Y.steady))).ge.trans
      (one.le_norm pos)).map (up T.ι)
  have last : (w * y).1 ∈ Y.wideSec (X.val n₀ · φ) := wideSec_mono (fun _ => by simp) (Y.wide.mul mem (e ▸ T.poly_mem le_rfl k.poly))
  exact ⟨w * y, (congrArg₂ _ same e).trans (map_mul ..).symm, last, inv_mem_wideSec last⟩

end FormsAsCovers.Summit.Prime.Yoneda
