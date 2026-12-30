import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Colourings
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Bipartitions

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam MeasureTheory Filter Topology
open scoped Pointwise

variable [Datum] {P Δ H A B : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]
  {a b c : Map P Δ H Hs Γ G} {S T : Set Gt} {x : H × P}

theorem graphTube_trans : x ∈ graphTube a b S → x ∈ graphTube b c T → x ∈ graphTube a c (T * S) := fun ⟨δ, s, l⟩ ⟨ε, t, k⟩ =>
  ⟨ε * δ, ⟨_, t, _, s, by simp [Lam.shift, mul_assoc]⟩, (logGap_triangle _ _ _).trans_lt (max_lt (by simpa [mul_smul]) k)⟩

theorem graphTube_symm : x ∈ graphTube a b S → x ∈ graphTube b a S⁻¹ := fun ⟨δ, s, l⟩ =>
  ⟨δ⁻¹, by simpa [Lam.shift, mul_assoc] using s, by rwa [← logGap_smul (unitMat δ), map_inv, smul_inv_smul, logGap_comm]⟩

theorem exists_rotation (u : Gt) : ∃ ρ : ZMod 3, ∀ᶠ v in 𝓝 u, ∀ g g' δ, Lam.shift g g' δ = v → (unitMat δ).1.det.valuation = ρ := by
  obtain ⟨ε, m⟩ : ∃ ε : Dˣ, (QuotientGroup.mk (unitAddr ε) : Addrˣ ⧸ G) = u.1 :=
    let ⟨ε, g, e⟩ := mem_Gt.1 u.2
    ⟨ε, e ▸ (QuotientGroup.mk_mul_of_mem _ g.2).symm⟩
  refine ⟨(unitMat ε).1.det.valuation, ?_⟩
  filter_upwards [((continuous_const_mul u⁻¹).tendsto u).eventually (G.isOpenEmbedding_toGt.isOpen_range.mem_nhds ⟨1, by simp⟩)]
  rintro _ ⟨k, e⟩ g g' δ rfl
  have o (g : G) : (QuotientGroup.mk (G.toGt g).1 : Addrˣ ⧸ G) = 1 := (QuotientGroup.eq_one_iff _).2 g.2
  obtain ⟨γ, rfl⟩ : ∃ γ : Γ, ε * γ = δ := ⟨⟨ε⁻¹ * δ, unitAddr_mem_G.1 <| (QuotientGroup.eq_one_iff _).1 <| by
    simpa only [Lam.shift, Subgroup.coe_mul, Subgroup.coe_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, o, inv_one, one_mul, mul_one, map_mul, map_inv, m,
      val_toGt] using congr((QuotientGroup.mk ($e.symm).1 : Addrˣ ⧸ G))⟩, mul_inv_cancel_left ..⟩
  rw [map_mul, Units.val_mul, Matrix.det_mul, show (unitMat γ).1.det = 1 from (Γ.toSL γ).2, mul_one]

theorem IsSteinberg.eventually_near {f} (s : IsSteinberg f) (u) {η : ℝ} (e : 0 < η) : ∀ᶠ v in 𝓝 u, ∀ y, |cochainMul f f v y - cochainMul f f u y| ≤ η := by
  obtain ⟨C, C', c, c', h⟩ := Γ.cocompact
  have k := s.continuous_mul s
  filter_upwards [(c.prod c').eventually_forall_of_forall_eventually (x₀ := u) (P := fun v y => |cochainMul f f v y - cochainMul f f u y| ≤ η) fun y _ =>
    ((k.sub ((k.uncurry_left u).comp continuous_snd)).abs.tendsto _).eventually_le_const (by simpa)] with v l y
  obtain ⟨γ, m⟩ := h y.1 y.2
  simpa only [s.periodic s _ γ y] using l (Γ.diag γ * y) m

theorem tameCanon_hsMap [Fintype A] (a : A) : (hsMap a).TameCanon (.pi fun _ => polarisation) := by
  classical
  have n (c : A) := (hsMap c).nef (nef_line polarisation)
  refine ⟨⟨_, 1, .sum (s := Finset.univ.erase a) fun c _ => n c, fun γ z => ?_⟩, _, 0, n a, by simp⟩
  rw [← Line.factor_add, Finset.add_sum_erase _ (fun c => (hsMap c).line (polarisation.line G)) (Finset.mem_univ a), Line.factor_sum, pow_one]; rfl

theorem IsTrop.eq_zero_of_tube [TatePeriod] [Fintype A] [Fintype B] [DecidableEq A] {f : Pt A B → ℝ} (h : IsTrop f) {i j : A} (n : i ≠ j) {g : Tr A B} {z}
    (m : (g, z) ∈ graphTube (.x B i) (.x B j) S) (k : ∀ δ z, Lam.shift (g.x i) (g.x j) δ ∈ S → unitMat δ • Pt.x z i = z.x j → f z = 0) : f z = 0 :=
  let ⟨δ, s, l⟩ := m
  (h.radial (coordinateSlide B j) z _ ((logGap_comm ..).trans_lt l)).symm.trans (k δ _ s (by simp [n]))

end SteinbergRankThree.Bundles
