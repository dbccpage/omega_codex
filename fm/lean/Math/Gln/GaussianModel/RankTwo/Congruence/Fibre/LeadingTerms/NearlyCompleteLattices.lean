import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FlatLattices

namespace RankTwoForms.Congruence.Fibre.Choice
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology
open RankTwoForms.Integers.Frames (Flat)
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝓢 : Surface K P)

structure Supplies (X : Frame K P) (𝓒 : Set (K.Mod Unit)) : Prop extends IsSublattice 𝓒 where
  lat_mem : X.lat ∈ 𝓒
  twist_mem {Y} (t) : Y ∈ 𝓒 → twist t Y ∈ 𝓒
  complete {w : Weight P} {o : Lattices.Lat → ℝ} {Y} {b Λ ε : ℝ} : w = 𝓢.w ∨ w = 𝓢.g ∧ o = (fun _ => b) → Measurable o → (∀ l, o l ∈ Set.Icc 0 b) →
    Y ≤ X.lat → X.lat ≲ Y → 0 ≤ Λ → 0 < ε → ∃ M ∈ 𝓒, M ≤ X.lat ∧ X.lat ≲ M ∧ Λ * len Y M ≤ len X.lat Y + ε ∧
      w.lenShare (X.vanish fun z => o (𝓢.plane z)) M ≤ (1 + Λ) * w.lenShare (X.vanish fun z => o (𝓢.plane z)) Y + ε
  flat {Y : Fin 2 → K.Mod Unit} {ρ δ k γ η} : (∀ j, Y j ∈ 𝓒 ∧ Y j ≤ X.lat ∧ X.lat ≲ Y j) → Flat 𝓢.g X.kernel ρ δ k Y → (∀ j, 0 < ρ j) → 0 < δ → 0 < k →
    γ ∈ Set.Ioc 0 1 → 0 < η → ∃ M : Fin 2 → K.Mod Unit, (∀ j, M j ∈ 𝓒 ∧ M j ≤ X.lat ∧ X.lat ≲ M j ∧ len (M j) (Y j) + len (twist k (Y j)) (M j) ≤ η) ∧
      ∀ θ > 0, Flat 𝓢.g X.kernel (fun j => (1 + γ) * ρ j) (10 * δ / γ) θ M

theorem exists_holds (c : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ η > 0, ∀ {X : Frame K P} {𝓒 Y} {m : Level} {k H : ℝ}, Supplies 𝓢 X 𝓒 → X.Valid → 0 ≤ m → m ≤ H → 0 ≤ k →
    k ≤ H → X.Holds 𝓢 m k c η Y → ∃ Z ∈ 𝓒, X.Holds 𝓢 m k c ε Z ∧ twist H X.lat ≤ Z ∧ X.len Y Z ≤ ε := by
  obtain ⟨Λ, l, big⟩ := exists_pos_lt_mul (show 0 < ε / 4 by positivity) (c + ε)
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (3 + Λ)
  refine ⟨η, p, fun {X 𝓒 Y m k H} s x m0 mH k0 kH ⟨i, w, defect, length⟩ => ?_⟩
  have u := x.unit_pos
  have r := x.rank_pos
  obtain ⟨γ, g, g₁, g₂⟩ : ∃ γ > 0, γ ≤ η * (X.κ * X.rank) ∧ γ ≤ η * X.rank := ⟨_, lt_min (mul_pos p u) (mul_pos p r), min_le_left .., min_le_right ..⟩
  have pos := mul_pos l p
  have near {M} (h : Λ * len Y M ≤ len X.lat Y + γ) : X.len Y M ≤ ε / 4 := by
    rw [x.len_eq, x.len_eq] at h
    exact le_of_mul_le_mul_left (by linear_combination h + g₁ + (X.κ * X.rank) * (length + big.le + small.le + pos.le + p.le)) (mul_pos l u)
  obtain ⟨M, a, mi, mw, ml, ms⟩ := s.complete (.inl rfl) m.measurable (fun l => ⟨m0 l, mH l⟩) i w l.le g
  obtain ⟨N, b, ni, nw, nl, ns⟩ := s.complete (.inr ⟨rfl, rfl⟩) measurable_const (fun _ => ⟨k0, le_rfl⟩) i w l.le g
  have close : X.len Y (M ⊓ N ⊔ twist H X.lat) ≤ ε / 2 := (x.len_mono le_rfl (le_sup_left (a := M ⊓ N))).trans <| by
    linarith [x.len_submodular Y M N, x.len_nonneg Y (M ⊔ N), near ml, near nl]
  refine ⟨M ⊓ N ⊔ twist H X.lat, s.supClosed (s.infClosed a b) (s.twist_mem H s.lat_mem), ⟨sup_le (inf_le_of_left_le mi) (twist_le _ (k0.trans kH)), by within, ?_,
    by linarith [x.len_triangle X.lat Y (M ⊓ N ⊔ twist H X.lat)]⟩, le_sup_right, by linarith⟩
  rw [Frame.defect, Space.share, Space.share, ← add_div, div_le_iff₀ r] at defect ⊢
  rw [Weight.lenShare_sup_of_le _ fun z => le_sup_of_le_left (twist_le_twist (mH _) le_rfl),
    Weight.lenShare_sup_of_le _ fun z => le_sup_of_le_left (twist_le_twist kH le_rfl)]
  linear_combination 𝓢.w.lenShare_le_lenShare (X.vanish fun z => m (𝓢.plane z)) (inf_le_left (a := M) (b := N)) +
    𝓢.g.lenShare_le_lenShare (X.vanish fun _ => k) (inf_le_right (a := M) (b := N)) + ms + ns + (1 + Λ) * defect + 2 * g₂ + X.rank * small.le

end RankTwoForms.Congruence.Fibre.Choice
