import Gln.GaussianModel.Ramanujan.HardFields.SumOfCopies
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Main

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations Lin.Sub Filter Topology Equiv Function
open Maass.HardSubspace₂ (Letters FlagTo)
open Maass.HardSubspace₂.Copies (Nearly ofMatrix atSite inside directSumFlag)
open GaussianFoundations.TestsBoundedBy (ends finitary)
open GaussianFoundations.Cube.InfiniteSiteLimit (HasOperatorLimit)
open scoped Nat

variable {L : Lin} [Ranked L] {ι ρ : Type} [Fintype ι] [Fintype ρ] [Nonempty ρ] {T : Letters ι} {p : ℕ} {D B : ℝ}

theorem exists_nearly [DecidableEq ι] [Nonempty ι] (sp : T.Spans) (pos : 0 < D)
    (first : ∀ M > 0, ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : HasChar L p) (y : GaussianFoundations.Flag (L.Sub _)), Maass.HardSubspace₂.IsFar (T.power M) (D * M) y) :
    ∃ B, ∀ n : ℕ, ∀ ε > 0, ∃ (L : Lin) (_ : Ranked L) (_ : HasChar L p) (z : Fin n → GaussianFoundations.Flag (L.Sub ι)), Nearly T (D / 100) B ε z := by
  obtain ⟨l, pl, h⟩ := Maass.HardSubspace₂.Copies.exists_star sp pos
  refine ⟨l + 2, fun n ε p => ?_⟩
  have small (f : ℝ → ℝ) (c : Continuous f) {ε} (p : f 0 < ε) : ∀ᶠ k : ℕ in atTop, f (k : ℝ)⁻¹ < ε :=
    ((c.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat).eventually_lt_const p
  obtain ⟨k, pk, k₁, k₂, k₃⟩ := ((eventually_gt_atTop 0).and <| (small (· ^ 2) (ε := D / 100) (by fun_prop) (by simpa)).and <|
    (small (fun x => (Nat.card (Fin n) * (l ^ 2 + 3) * x / 2 + x) * Nat.card ι) (ε := ε) (by fun_prop) (by simpa)).and <|
    small (fun x => 2 * (x * Nat.card ι) ^ 2) (ε := ε) (by fun_prop) (by simpa)).exists
  obtain ⟨N, pN, h⟩ := h n _ ⟨by positivity, k₁⟩
  obtain ⟨L, _, _, _, y, far⟩ := first N pN
  obtain ⟨M, a, star⟩ := h (P := ⊤) (fun _ _ => isClosed_univ) (fun _ => trivial) far
  obtain ⟨m, -, near⟩ := star.nearly pl.le pk k₂.le k₃.le
  exact ⟨_, _, inferInstance, _, near⟩

theorem mem_directSumFlag {y : ρ → GaussianFoundations.Flag (L.Sub ι)} {t x} : x ∈ directSumFlag y t ↔ ∀ q, (fun i => ofCoords.symm (x i) q) ∈ y q t :=
  mem_flagMapToSummed.trans (by simp)

def opOf (f : Mat ρ ρ) : AddMonoid.End (summed L ρ).M := ofCoords.toAddMonoidHom.comp (f.app.comp ofCoords.symm.toAddMonoidHom)

theorem opOf_apply (f : Mat ρ ρ) (x : (summed L ρ).M) : opOf f x = ofCoords (f.app (ofCoords.symm x)) := rfl

theorem opOf_mem (f : Mat ρ ρ) : opOf (L := L) f ∈ ends ⊤ :=
  ⟨flagMapToSummed (ker (f.comp (.pull (.inl (), ·)) - .pull (.inr (), ·))), fun x => by simp [sub_eq_zero, opOf_apply, AddEquiv.eq_symm_apply], trivial⟩

theorem opOf_mul (f g : Mat ρ ρ) : opOf (L := L) f * opOf g = opOf (f.comp g) := AddMonoid.End.ext _ fun x => by simp [opOf_apply]

theorem opOf_one : opOf (L := L) (1 : Mat ρ ρ) = 1 := AddMonoid.End.ext _ fun x => by simp [opOf_apply]

theorem opOf_add (f g : Mat ρ ρ) : opOf (L := L) f + opOf g = opOf (f + g) :=
  AddMonoid.End.ext _ fun x => show opOf f x + opOf g x = _ by simp [opOf_apply]

theorem opOf_mem_directSumFlag {f : Mat ρ ρ} {y z : ρ → GaussianFoundations.Flag (L.Sub ι)} {t} (h : ∀ v : ι → ρ → L.M, (∀ q, (v · q) ∈ y q t) → ∀ q, (fun i => f.app (v i) q) ∈ z q t) :
    ∀ x ∈ directSumFlag y t, (fun i => opOf f (x i)) ∈ directSumFlag z t := fun x m => mem_directSumFlag.2 (by simpa [opOf_apply] using h _ (mem_directSumFlag.1 m))

variable (L T D B) in
structure Registers where
  z : Site → GaussianFoundations.Flag (L.Sub ι)
  near : Nearly T D B 0 z
  θ : finitary →* AddMonoid.End L.M
  u : Site → (∀ n : ℕ, Matrix (Fin n !) (Fin n !) ℤ) →+* AddMonoid.End L.M
  θ_mem (σ) : θ σ ∈ ends ⊤
  u_mem (s a) : u s a ∈ ends ⊤
  same (s) {a b} : (∀ᶠ n in atTop, a n = b n) → u s a = u s b
  θ_u (σ s a) : θ σ * u s a = u (σ.1 s) a * θ σ
  u_u {s t} (a b) : s ≠ t → Commute (u s a) (u t b)
  θ_z (σ s t) : ∀ x ∈ z s t, (fun i => θ σ (x i)) ∈ z (σ.1 s) t
  u_z (r a s t) : ∀ x ∈ z s t, (fun i => u r a (x i)) ∈ z s t

theorem exists_registers (h : ∀ n : ℕ, ∀ ε > 0, ∃ (L : Lin) (_ : Ranked L) (_ : HasChar L p) (z : Fin n → GaussianFoundations.Flag (L.Sub ι)), Nearly T D B ε z) :
    ∃ (L : Lin) (_ : Ranked L) (_ : HasChar L p), Nonempty (Registers L T D (B + 1)) := by
  choose L _ _ x h using fun I : Finset Site => h I.card (1 / (I.card + 1)) (by positivity)
  have (n : ℕ) : NeZero n ! := ⟨n.factorial_ne_zero⟩
  let K (I : Finset Site) := summed (L I) (Perm I × (I → Fin (I.card)!))
  let y s I : GaussianFoundations.Flag ((K I).Sub ι) := if m : s ∈ I then directSumFlag fun q => x I (I.equivFin (q.1⁻¹ ⟨s, m⟩)) else 0
  have near (I : Finset Site) : Nearly T D B (1 / (I.card + 1)) fun s : I => y s I := by
    simpa only [y, Finset.coe_mem, dite_true] using! Nearly.nearly_directSumFlag fun q : Perm I × (I → Fin (I.card)!) => (h I).comp (I.equivFin.injective.comp q.1⁻¹.injective)
  have card : Tendsto (Finset.card (α := Site)) atTop atTop := tendsto_card_atTop_atTop
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Site))
  have : Unbounded (𝒰 : Filter (Finset Site)) := ⟨_, card.mono_left le⟩
  have mem s : ∀ᶠ I : Finset Site in 𝒰, s ∈ I := le (GaussianFoundations.Flag.eventually_mem_finset s)
  choose z f using fun s => Maass.HardSubspace₂.exists_flagTo (ultra 𝒰 K) (y := y s) (fun _ => trivial)
    (Maass.HardSubspace₂.unifSq_of_bounded ((mem s).mono fun I m => (near I).bounded ⟨s, m⟩))
  obtain ⟨r, e⟩ : ∃ r : finitary → ∀ I : Finset Site, Perm I, ∀ σ, ∀ᶠ I in 𝒰, Perm.ofSubtype (r σ I) = σ.1 := by
    refine ⟨fun σ I => Function.invFun Perm.ofSubtype σ.1, fun ⟨σ, J, e⟩ => le ((eventually_ge_atTop J).mono fun I l => Function.invFun_eq ?_)⟩
    have k s : σ s ≠ s → s ∈ I := not_imp_comm.1 fun n => e s (mt (@l s) n)
    exact ⟨σ.subtypePerm fun s => by have := k (σ s); have := k s; grind [σ.injective], Perm.ofSubtype_subtypePerm _ k⟩
  have lim (a : ∀ I, Mat _ _) : ∃ b, HasOperatorLimit (ultra 𝒰 K) (fun I => opOf (a I)) b ∧ b ∈ ends ⊤ := by
    choose G g _ using fun I => opOf_mem (L := L I) (a I)
    exact (Cube.InfiniteSiteLimit.exists_graph (Λ := ultra 𝒰 K) (G := G) trivial g).imp fun b e => ⟨⟨G, trivial, g, e⟩, _, e, trivial⟩
  choose θ tθ mθ using fun σ => lim fun I => .pull fun q => ((r σ I)⁻¹ * q.1, q.2 ∘ r σ I)
  choose u tu mu using fun s (a : ∀ n : ℕ, Matrix (Fin n !) (Fin n !) ℤ) => lim fun I => if m : s ∈ I then inside _ (atSite ⟨s, m⟩ (ofMatrix (a _))) else 1
  have moved σ s : ∀ᶠ I in 𝒰, ∃ (m : s ∈ I) (k : σ.1 s ∈ I), r σ I ⟨s, m⟩ = ⟨_, k⟩ := by
    filter_upwards [mem s, e σ] with I m e; simp [← e, Perm.ofSubtype_apply_of_mem _ m, m]
  refine ⟨_, _, inferInstance, z, .of_flagTo (J := fun I => I) f (tendsto_one_div_add_atTop_nhds_zero_nat.comp (card.mono_left le)) mem near,
    ⟨⟨θ, (tθ 1).eq_one ?_⟩, fun σ τ => (tθ _).mul (tθ _) (tθ _) ?_⟩,
    fun s => .mk' ⟨⟨u s, (tu s 1).eq_one ?_⟩, fun a b => (tu ..).mul (tu ..) (tu ..) ?_⟩ fun a b => (tu s _).add (tu s _) (tu s _) ?_, mθ, mu,
    fun s a b k => ((tu s a).mul (tu s b) .one ?_).trans (mul_one _), fun σ s a => (tθ σ).square (tu s a) (tu _ a) (tθ σ) ?_,
    fun {s t} a b n => (tu s a).square (tu t b) (tu t b) (tu s a) ?_,
    fun σ s => (f s).maps (f _) (tθ σ) tendsto_const_nhds ?_, fun t a s => (f s).maps (f _) (tu t a) tendsto_const_nhds ?_⟩
  · filter_upwards [e 1] with I e
    rw [show r 1 I = 1 from Perm.ofSubtype_injective (by simpa using e)]; exact opOf_one
  · filter_upwards [e σ, e τ, e (σ * τ)] with I a b c
    rw [opOf_mul, show r (σ * τ) I = r σ I * r τ I from Perm.ofSubtype_injective (by simp [a, b, c])]
    exact congrArg _ (Mat.ext (by simp [mul_assoc, comp_def]))
  · filter_upwards [mem s] with I m
    exact (congrArg _ (Mat.ext (by simp [m, inside, atSite, ofMatrix, Matrix.one_apply]))).trans opOf_one
  · filter_upwards [mem s] with I m
    rw [opOf_mul]; exact congrArg _ (Mat.ext fun v q => by
      simpa [m, inside, atSite, ofMatrix, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc] using Finset.sum_comm)
  · filter_upwards [mem s] with I m
    rw [opOf_add]; exact congrArg _ (Mat.ext (by simp [m, inside, atSite, ofMatrix, add_mul, Finset.sum_add_distrib]))
  · filter_upwards [(card.mono_left le).eventually k] with I k; rw [k, mul_one]
  · filter_upwards [moved σ s] with I ⟨m, k, e⟩
    rw [opOf_mul, opOf_mul]; exact congrArg _ (Mat.ext (by simp [m, k, ← e, inside, atSite, update_comp_equiv]))
  · filter_upwards [mem s, mem t] with I m k
    replace n : (⟨s, m⟩ : I) ≠ ⟨t, k⟩ := by simpa
    rw [opOf_mul, opOf_mul]; refine congrArg _ (Mat.ext fun v q => ?_)
    simp only [m, k, dite_true, inside, atSite, ofMatrix, Mat.comp_app, Mat.of_app, update_of_ne n, update_of_ne n.symm, Finset.smul_sum, update_comm n]
    rw [Finset.sum_comm]; simp only [smul_comm (a _ _ _)]
  · filter_upwards [moved σ s] with I ⟨m, k, e⟩ t
    simp only [y, m, k, dite_true, sub_zero, ← e]
    exact opOf_mem_directSumFlag fun v h q => by simpa using h ((r σ I)⁻¹ * q.1, q.2 ∘ r σ I)
  · filter_upwards [mem s, mem t] with I m k w
    simp only [y, m, k, dite_true, sub_zero]
    refine opOf_mem_directSumFlag fun v h q => ?_
    simp only [inside, atSite, Mat.of_app]
    exact Maass.HardSubspace₂.Copies.app_mem (x := fun j i => v i (q.1, update q.2 ⟨t, k⟩ j)) _ (fun j => h (q.1, update q.2 ⟨t, k⟩ j)) _

end RamanujanBound.HardFields
