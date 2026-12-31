import Gln.Reciprocity.FontaineMazur.Local.Transport.Boxes
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Shape.RationalRepresentation

noncomputable section

open Real NumberField FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Local

open Transport
open Lattice (Far levels IsShape)

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {w r : ℕ} [NeZero r]

section

variable {T : Tower K Ω G} {B : Boxes.Base} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {V : Lattice.Rep T B (Fin r)}
  {σ : InfinitePlace B.E} {real : Prop} {D : Radii B}

theorem Transport.sum_mul_radii (k : ℝ) (D : Radii B) : ∑ w, 2 * (k * D w) = k * degree D := by
  simp only [degree_apply, Finset.mul_sum, mul_left_comm]

theorem Transport.Fits.isShape (h : Fits D) : IsShape levels (fun k => k) (fun _ => 1) fun k w => k * D w := by
  constructor <;> refine Scale.small_of_nonpos fun k => ?_ <;> simp only [sum_mul_radii, Nat.cast_one, log_one] <;>
    nlinarith [h.1, h.2, k.cast_nonneg (α := ℝ)]

theorem Transport.readable_one (k : ℕ) : Lattice.Readable B real k 1 := .inl rfl

open Classical in
def Lattice.Far.boxes (F : Far V σ real) (q : ℕ) (sub : V.sub = ⊤) (adic : V.adic = R) (hβ : V.β = w / 2) : FarBoxes T q w R where
  level := F.level
  mild := F.isMild q
  start k := 3 * F.far k
  point D := if h : Transport.Fits D then F.point readable_one h.isShape else fun _ _ => 0
  regular h := by
    rw [dif_pos h]
    exact (F.isRegularFamily readable_one h.isShape).mono (fun _ => le_rfl) (by simp)
  crude s D x far := by
    split_ifs with h
    exacts [F.isCrudeSubgroup _ readable_one h.isShape far, Scale.isCrudeSubgroup_zero (P := fun _ => G.points)]
  flat {s} E D x h far g m mem := by
    rw [dif_pos h] at mem ⊢
    simpa using (F.arrow_flat s.scale readable_one h.isShape (g := fun k => ⟨0, g k⟩) (by simp [sub]) (s.scale.small_const |0|) far
      (by simpa using far)).map_mem (fun k => (acts k R (T.gal (g k))).prodMap (.id _)) mem
      fun k a => Prod.ext (by simp [act_fst, V.matrix_fst, adic, acts_apply]) (Subsingleton.elim ..)
  dim_eq {s} E D h far := by
    rw [dif_pos h]
    exact (F.dim_eq readable_one h.isShape (x := s.point) E far).trans (congrArg _ (funext fun k => by rw [sum_mul_radii, Fintype.card_fin]; ring))
  smul_mem {s} E D D' a m h h' far size mem := by
    obtain ⟨f, small, le⟩ := size
    rw [dif_pos h] at mem
    rw [dif_pos h', smul_eq_map E _ (fun k => DistribSMul.toAddMonoidHom _ (algebraMap _ B.Adic (a k))) fun _ _ => rfl]
    simpa using (F.arrow_scale s.scale readable_one h.isShape (x := s.point) h'.isShape far (a := a)
      (sized_of_small small fun k _ w => by simpa [B.norm_emb_apply, add_comm, mul_sub] using le k w)).map_mem
      (fun k => (DistribSMul.toAddMonoidHom _ (algebraMap _ B.Adic (a k))).prodMap (.id _)) mem
      fun k x => Prod.ext (by
        simp only [act, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
        exact Matrix.ext fun j l => (Algebra.smul_def (algebraMap _ B.Adic (a k)) (x.1 j l)).symm)
        (Subsingleton.elim ..)
  nested {s} E D j ε h h' far rate := by
    rw [dif_pos h, dif_pos h']
    have eq (a b : ℝ) : (.central (a + b) : Pt K) = .central a * .central b := by ext <;> simp
    simp only [eq]
    refine F.nested readable_one h.isShape (x := s.point) E h'.isShape far (fun _ => by positivity)
      (fun _ => (Scale.Small.const_mul rate (w / 2 * log q)).mono fun k => ?_) (by simp)
    grw [← le_abs_self]
    exact le_of_eq (by simp [hβ, growth]; ring)
  complement {s} E D h far := by
    rw [dif_pos h]
    have unit := B.unit_pos
    refine ⟨fun k => cutAt k 1 (fun w => k * D w) true, ((OverLevels.small (h.isShape.small_cutAt true)).const_mul |B.unit⁻¹|).mono fun k => ?_, fun m mem => ?_⟩
    · rw [← abs_mul, abs_sub_comm, sum_mul_radii, cond_true]
      exact le_of_eq (congrArg _ (by field_simp; ring))
    · rw [smul_eq_map E _ (fun k => DistribSMul.toAddMonoidHom _ (B.gen ^ cutAt k 1 (fun w => k * D w) true)) fun _ _ => rfl] at mem ⊢
      have deep : s.scale.Small fun k => s.u k - log (size (s.δ k • T.primes q)) :=
        (s.comparable.add (s.scale.small_const (-log (MeasureTheory.volume.real {v | T.prime v = q})))).mono fun k => by
          rw [← s.whole_depth, s.whole.size_depth, log_mul (s.whole.δ_pos k).ne' (s.whole.isBand k).real_pos.ne']
          simp only [Situation.whole_δ, Situation.whole_band]; linarith
      simpa using F.eq_zero_of_inner readable_one h.isShape (x := s.point) E far deep
        ((F.admits _ _ h.isShape).inner_tails_self (F.isBox _ readable_one h.isShape far))
        (f := fun k => (AddMonoidHom.inl _ _).comp (DistribSMul.toAddMonoidHom _ (B.gen ^ cutAt k 1 (fun w => k * D w) true)))
        (fun k a j l => ⟨show _ ∈ power B k _ from power_eq .. ▸ Ideal.mem_span_singleton.2 ⟨a j l, Algebra.smul_def (B.gen ^ _) (a j l)⟩, trivial⟩)
        (m := m) (by simpa using mem)

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {B : Character.AdicBase ℓ} {bad : Finset ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic}

theorem IsIntegralForm.nonempty_farBoxes (h : IsIntegralForm B bad w R) (T : Tower K Ω G) (q : ℕ) :
    Nonempty (Transport.FarBoxes T q w R) :=
  (h.nonempty_far T (Classical.arbitrary _)).map fun F => F.boxes q rfl rfl rfl

end FontaineMazurTheory.Local
