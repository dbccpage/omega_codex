import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.LargeTests
import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.GenericPoints.TestTransfer

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surface Var Orbit
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {H : Set G} {A : Set P}

omit [IsRich Ω] in
theorem Surface.eventually_forall_smul {C : Set G} (c : IsCompact C) {p : P → Prop} (h : ∀ᶠ x in S.generic, p x) : ∀ᶠ x in S.generic, ∀ g ∈ C, p (g • x) :=
  (Eventually.curry (p := fun a : P × G => p (a.2 • a.1))
    (c.mem_prod_nhdsSet_of_forall fun _ _ => S.tendsto_smul_of_tendsto tendsto_snd tendsto_fst h)).mono fun _ h => h.self_of_nhdsSet

theorem Frame.HasUniformTests.denseOrbits (k : HasUniformTests v.frames H A) (one : 1 ∈ H) (dense : ∃ᶠ x in S.generic, x ∈ A ∧ v.Rational x) : v.DenseOrbits H := by
  intro L _ _ j z a b ι _ T ψ X m f c ε p
  have h : Extends j z := ⟨a, b _⟩
  have := Fintype.ofFinite ι
  by_contra! n
  replace n (g) (k : g ∈ H) : rk (Lin.Sub.pi (fun i => z ((T i).K (g • v.pt) (ψ i))) ⊔ j X) + 2 * (ε / 2) ≤ rk (block T ψ v.pt ⊔ X) := by
    have e : rk (Lin.Sub.pi fun i => z ((T i).K (g • v.pt) (ψ i))) = rk (block T ψ v.pt) := by
      simp [block, h.rk_eq (regular_K_smul (m _) (f _) g), S.rk_K (f _)]
    linarith [n g k, rk_sup_add_inf (block T ψ v.pt) X, rk_sup_add_inf (Lin.Sub.pi fun i => z ((T i).K (g • v.pt) (ψ i))) (j X), j.rk_eq c]
  have s : Orbit.Sparse j z H := (thin_special m f c h (dense.mono fun _ => And.right) (half_pos p)).mono fun α l δ q => by
    filter_upwards [l δ q, huge_off v Set.countable_empty] with T₀ ⟨Q, o, e, l⟩ ⟨m₀, _⟩
    exact ⟨Q, o, e, fun g k => v.act_K g m₀ α ▸ l _ (h.act g) (by simpa only [v.act_K g (m _)] using n g k)⟩
  obtain ⟨E, C, o, k⟩ := s.meets h k
  obtain ⟨φ, inside, near⟩ := exists_inside (L := L) m f (half_pos p)
  obtain ⟨x, ⟨mem, r⟩, gen⟩ := (dense.and_eventually (S.eventually_forall_smul ((S.compact_nhd.inv.mul E.hasCompactSupport).mul o)
    ((v.generic ι T ψ X m c).eventually_const_lt (sub_lt_self _ (half_pos p))))).exists
  obtain ⟨g, mem, k⟩ := k x mem r
  refine (k.and (misses_cell h (r.smul g) (E := E) m f inside fun u k => ?_)).exists.elim fun _ h => h.1 h.2
  by_contra! l
  have d i := (r.smul g).smul u _ (m i) (ψ i)
  have : rk (block T ψ (u • g • x) ⊔ X) ≤ rk (Lin.Sub.pi (fun i => z ((T i).K v.pt (φ i))) ⊔ j X) := by
    rw [block, ← j.rk_eq (v.const.sup (v.const.pi d) c), j.map_sup (v.const.pi d) c, j.map_pi d]
    exact rk_mono (sup_le_sup_right (Lin.Sub.pi_mono l) _)
  replace gen := gen _ (Set.mul_mem_mul k mem)
  replace n := n 1 one
  simp only [exc, mul_smul, one_smul] at gen n
  linarith [near z a (j X)]

end SteinbergRankThree
