import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.ValueSections
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields

noncomputable section
namespace SteinbergRankThree.Line.Stretch
open GaussianFoundations GaussianFoundations.Motives Maass Maass.Legs Maass.Legs.Exact Filter Topology Polynomial

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [World L'] {𝒯 : Ultrafilter ℕ} {e : ℕ → ℕ+}
  (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') (W : AllFields τ L) (j : F →+* Qbar) {w : ℝ} {R : Set Site}

theorem exists_monomials (𝓜 : Matrices τ F Adic.Admissible L) {n : τ → ℕ} (B : Chart fun i => Fin (n i)) (p : 0 < w) (h : ∀ i, n i = ⌊w * τ.N i⌋₊ + 1)
    (z : op 𝓜 B (fun _ => 1) ≠ 0) : ∃ T : Polys 𝓜, T.width = w ∧ T.sites = B.sites ∧
      ∀ a η, T.cut a η = op 𝓜 B (fun i => .of fun u v => (X ^ v.1 %ₘ (X - C a) ^ ⌊η * τ.N i⌋₊).coeff u) ∧
        Adic.Admissible fun i => Matrix.of fun u v : Fin (n i) => (X ^ v.1 %ₘ (X - C a) ^ ⌊η * τ.N i⌋₊).coeff u := by
  let T : Polys 𝓜 := ⟨_, B, fun _ u => X ^ u.1, w, p, by simpa [h] using ((IsLen.floor (τ := τ) p.le).add (.const 1)).2, by simp,
    .of_zero_one (by simp [em']), ⟨fun i => .of fun u k => if u.1 = k then 1 else 0, .of_zero_one (by simp [em']), .of_forall fun i k l => by
      rw [Fintype.card_fin] at l; lift k to Fin (n i) using l; simp [Fin.val_inj]⟩, by rw [op] at z; convert z⟩
  refine ⟨T, rfl, rfl, fun a η => ?_⟩
  have m := T.admissible_mat (modulus a η).op
  have k : ∀ᶠ i in τ.𝒰, T.mat (fun i p => p %ₘ (X - C a) ^ ⌊η * τ.N i⌋₊) i = .of fun u v : Fin (n i) => (X ^ v.1 %ₘ (X - C a) ^ ⌊η * τ.N i⌋₊).coeff u :=
    (T.coord_monomial (fun _ => .refl _) fun _ _ => rfl).mono fun _ h => Matrix.ext fun _ _ => h ..
  exact ⟨op_congr 𝓜 B k m, m.congr k⟩

theorem exists_frames (p : 0 < w) (c : R.Countable) :
    ∃ (T' : Polys ((AllFields.stretch Λ fun _ => W).wide j).toMatrices) (T : ℕ → Polys (W.wide j).toMatrices), T'.width = w ∧ Disjoint R T'.sites ∧
      (∀ t, (T t).width = e t * w) ∧ (∀ t, Disjoint R (T t).sites) ∧ ∀ a η, Λ.ToMap (fun t => (T t).cut a (e t * η)) (T'.cut a η) := by
  set 𝓜 := ((AllFields.stretch Λ fun _ => W).wide j).toMatrices
  obtain ⟨B, d, z⟩ := exists_chart 𝓜 (ι := fun i => Fin (⌊w * (τ.stretch 𝒯 e).N i⌋₊ + 1))
    (by simpa only [Fintype.card_fin] using poly_of_tendsto ((IsLen.floor (τ := τ.stretch 𝒯 e) p.le).add (.const 1)).2) (.of_forall fun _ => ⟨0⟩) c
  have lim {a} (m : Adic.Admissible a) : Λ.ToMap (fun t => op (W.wide j).toMatrices (B.term t) fun i => a (t, i)) (op 𝓜 B a) := Wide.to_stretch Λ e _ _ B m
  have one (K : Lin) [World K] : dist (1 : K.Map Unit Unit).graph (0 : K.Map Unit Unit).graph ≠ 0 := fun h => by
    simpa using congrArg (rk ·.range) (Lin.Map.graph_injective (dist_eq_zero.1 h))
  obtain ⟨T', w', s', h'⟩ := exists_monomials 𝓜 B p (fun _ => rfl) fun h => one L' (by rw [← z, h, dist_self])
  have q t : 0 < e t * w := mul_pos (mod_cast (e t).2) p
  have ne : ∀ᶠ t in 𝒯, op (W.wide j).toMatrices (B.term t) (fun _ => 1) ≠ 0 :=
    ((Limit.To.tendsto_dist (z ▸ lim .one) (Limit.ToMap.ofMat (Λ := Λ.toLimit) 0)).eventually_ne (b₂ := 0) (by simpa using one L')).mono fun t h k => h (by simp [k])
  have (t : ℕ) : ∃ T : Polys (W.wide j).toMatrices, T.width = e t * w ∧ Disjoint R T.sites ∧ (op (W.wide j).toMatrices (B.term t) (fun _ => 1) ≠ 0 → ∀ a (η : ℝ),
      op (W.wide j).toMatrices (B.term t) (fun i => .of fun u v => (X ^ v.1 %ₘ (X - C a) ^ ⌊η * (τ.stretch 𝒯 e).N (t, i)⌋₊).coeff u) = T.cut a (e t * η)) := by
    have k (η : ℝ) i : ⌊e t * η * τ.N i⌋₊ = ⌊η * (τ.stretch 𝒯 e).N (t, i)⌋₊ := by push_cast; ring_nf
    by_cases z : op (W.wide j).toMatrices (B.term t) (fun _ => 1) = 0
    · exact (Polys.exists_frame _ (q t) c).imp fun _ h => ⟨h.1, h.2.2, absurd z⟩
    obtain ⟨T, w, s, h⟩ := exists_monomials _ (B.term t) (q t) (fun i => by rw [k]) z
    exact ⟨T, w, s ▸ d, fun _ a η => by simp only [(h _ _).1, k]⟩
  choose T w d' h using this
  exact ⟨T', T, w', s' ▸ d, w, d', fun a η => (h' a η).1 ▸ (lim (h' a η).2).congr (ne.mono fun t n => h t n a η)⟩

end SteinbergRankThree.Line.Stretch
