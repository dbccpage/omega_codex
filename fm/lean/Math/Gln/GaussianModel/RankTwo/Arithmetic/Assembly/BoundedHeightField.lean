import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Basic
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct
import Gln.GaussianModel.RankTwo.Square.Functions

noncomputable section
namespace RankTwoForms.Arithmetic.ArithmeticSynthesis
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {L : Lin} [World L] {I J ι κ : Type} [Finite ι] [Finite κ] (P : SubField L) (𝒰 : Ultrafilter I) (H : I → ℝ)

def lowClass : Class (FieldUltrapower 𝒰 L) where
  Mem X := ∃ Z c, HasLim Z ∧ (∀ i, P (Z i) ∧ Bdl (Z i)) ∧ (∀ᶠ i in 𝒰, ht (Z i) ≤ c * H i) ∧ ulim 𝒰 Z = X
  top := ⟨fun _ => ⊤, 0, inferInstance, by simp⟩
  inf := by
    rintro _ _ _ _ ⟨X, c, _, x, l, rfl⟩ ⟨Y, d, _, y, k, rfl⟩
    exact ⟨_, c + d, inferInstance, fun i => ⟨P.inf (x i).1 (y i).1, Bdl.inf (x i).2 (y i).2⟩,
      (l.and k).mono fun i h => by linarith [ht_inf_le (x i).2 (y i).2], ultralimit_inf X Y⟩
  map := by
    rintro _ _ _ _ f _ ⟨X, c, _, x, l, rfl⟩
    exact ⟨_, c, inferInstance, fun i => ⟨P.map (x i).1, Bdl.map (x i).2⟩, l.mono fun i => (ht_map_le f (x i).2).trans, ultralimit_map₂ X f⟩
  comap := by
    rintro _ _ _ _ f _ ⟨X, c, _, x, l, rfl⟩
    exact ⟨_, c, inferInstance, fun i => ⟨P.comap (x i).1, Bdl.comap (x i).2⟩, l.mono fun i => (ht_comap_le f (x i).2).trans, ultralimit_comap X f⟩

def low : SubField (FieldUltrapower 𝒰 L) := ⟨(lowClass P 𝒰 H).closure, Class.closed_closure _, fun g _ h => map_mem_closure (f := (perm g ·)) (by fun_prop) h <| by
  rintro _ ⟨X, c, _, x, l, rfl⟩
  exact ⟨_, c, inferInstance, fun i => ⟨P.perm_mem g (x i).1, (subbundle_perm_iff g).2 (x i).2⟩, l.mono fun i => (ht_perm g (x i).2).trans_le, ultralimit_perm X g⟩⟩

variable {P 𝒰 H}

theorem low_le : low P 𝒰 H ≤ P.upow 𝒰 := fun ι _ _ h =>
  closure_minimal (by rintro _ ⟨Z, _, s, z, _, e⟩; exact ⟨Z, s, fun i => (z i).1, e⟩) ((P.upow 𝒰).closed ι) h

theorem constants_le_low (l : Integers.constants L ≤ P) : (Integers.constants L).upow 𝒰 ≤ low P 𝒰 H := fun _ _ _ ⟨Z, s, z, e⟩ =>
  subset_closure ⟨Z, 0, s, fun i => ⟨l (z i), (z i).1⟩, .of_forall fun i => by simp [(z i).2], e⟩

theorem low_ultralimit {X : I → L.Sub ι} [HasLim X] (h : ∀ ε > 0, ∀ᶠ i in 𝒰, Square.Low P ε (H i) (X i)) : low P 𝒰 H (ulim 𝒰 X) := by
  refine Metric.mem_closure_iff.2 fun ε p => ?_
  have : Nonempty {Z : L.Sub ι // P Z ∧ Bdl Z} := ⟨⊤, by simp⟩
  obtain ⟨Z, z⟩ := (show ∀ᶠ i in 𝒰, ∃ Z : {Z : L.Sub ι // P Z ∧ Bdl Z}, dist Z.1 (X i) ≤ ε / 2 ∧ ht Z.1 ≤ H i from
    (h _ (half_pos p)).mono fun _ ⟨Z, a, b, c⟩ => ⟨⟨Z, a, b⟩, c⟩).choice
  obtain ⟨S, c, o⟩ := HasLim.exists_on X
  obtain ⟨g, f, s⟩ := Nullstellensatz.exists_supported_copy c fun i => (Z i).1
  have := HasLim.mk s
  refine ⟨_, ⟨_, 1, this, fun i => by simpa using (Z i).2, z.mono fun i z => by simpa [ht_perm _ (Z i).2.2] using z.2, rfl⟩,
    (dist_ultralimit_le (z.mono fun i z => ?_)).trans_lt (half_lt_self p)⟩
  rw [← On.fixed (o i) (f i), (perm (g i)).dist_eq, dist_comm]
  exact z.1

theorem keeps_low [Sheaves L] [Places L] {Ω : Lin} [Tensor Ω] {𝒱 : Ultrafilter J} {u v a} (t : Tendsto u 𝒱.toFilter 𝒰.toFilter) {x : Point (FieldUltrapower 𝒱 L) Ω}
    (r : Remote.IsReduction v a (𝓝[>] 0) x) (f : Mat ι κ) (h : ∀ (Z : I → L.Sub ι) (c), ∀ h > 0, ∀ η > 0, ∀ᶠ j in 𝒱,
      Bdl (Z (u j)) ∧ ht (Z (u j)) ≤ c * H (u j) → rk ((Z (u j)).map f) - Remote.rkAt (v j) (h * a j) f (Z (u j)) ≤ η) {X} (m : low P 𝒰 H X) :
    rk (X.map f) ≤ rk ((x (FieldUltraproduct.reindex (fun _ => L) t X)).map f) := by
  have c (y : Point (FieldUltrapower 𝒰 L) Ω) : IsClosed {X : Lin.Sub _ ι | rk (X.map f) ≤ rk ((y X).map f)} := isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ (c (x.after (FieldUltraproduct.reindex (fun _ => L) t))) m
  rintro _ ⟨Z, c, _, z, l, rfl⟩
  have := HasLim.comp Z u
  refine le_of_forall_lt_imp_le_of_dense (α := ℝ) fun b k => ?_
  obtain ⟨b', k, k'⟩ := exists_between k
  rw [Point.after_apply, FieldUltraproduct.reindex_ultralimit]
  refine r.le_rk_map (eventually_mem_nhdsWithin.mono fun θ p => ?_).frequently
  filter_upwards [h Z c θ p _ (sub_pos.2 k), t.eventually (l.and ((tendsto_rk_ultralimit 𝒰 fun i => (Z i).map f).eventually_const_lt (u := b') (by simpa using k')))] with j h l
  linarith [h ⟨(z _).2, l.1⟩]

end RankTwoForms.Arithmetic.ArithmeticSynthesis
