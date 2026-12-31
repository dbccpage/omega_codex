import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.GraphRanks
import Gln.GaussianModel.SteinbergForms.Model.Reduction.GroundFieldPoints

noncomputable section

namespace SteinbergForms.Local
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology Set Theta Sections
open GaussianFoundations.Motives (Qbar)

variable [Datum] [SteinbergRankThree.Datum] {k : Lin} (T : Test k CM.Label Address)

abbrev _root_.SteinbergForms.Theta.Test.toFar {K : Lin} (Y : Fin T.m → K.Sub Unit) : Test K CM.Label D := ⟨T.n, T.label, T.degree, T.degree_pos, T.m, T.factor, (T.site ·), T.order, Y⟩

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] (C : TrueCover O) [C.Large]

def _root_.SteinbergForms.TrueCover.tameFamily (l : CM.Label) : Family C.FarSpace Address := (C.farFamily l).comap Subtype.val

theorem count_tameFamily (B) : (T.config C.tameFamily).count (C.farLegs.emb <| B ·) = C.genericCount (T.toFar B) := C.count_farFamily (T.toFar B)

theorem count_generic [Tensor k] (i : SitedFieldEmbedding k (LegField C.N)) : T.count (C.farLegs.emb.comp i) C.tameFamily = C.genericCount (T.toFar (i <| T.mark ·)) :=
  count_tameFamily T C (i <| T.mark ·)

theorem continuous_tameFamily [Tensor k] (i : SitedFieldEmbedding k (LegField C.N)) : Family.Continuous (C.farLegs.emb.comp i) C.tameFamily := fun T =>
  (C.continuous_genericCount (T.toFar (i <| T.mark ·))).congr fun q => (count_tameFamily (T.vary q) C _).symm

omit [SteinbergRankThree.Datum] in
theorem genericCount_relabel {g} (h : CM.det g = 1) (T : C.Test) : C.genericCount (T.relabel fun l => (g * l.1, l.2)) = C.genericCount T := by
  simpa [Test.map, Legs.actEmb, Prod.mk_one_one, PAction.one_apply] using C.genericCount_move 0 ⟨(1, g⁻¹), C.mem_pairs.2 (by simp [h, Prod.mk_one_one])⟩ T

omit [SteinbergRankThree.Datum] [Legs.Claims O.W] [C.Large] in
variable {C} in
theorem modulus_of_pair {z g} (h : (z, g⁻¹) ∈ C.pairs) : modulus g = Real.exp (C.Z.pos z) := by
  rw [SteinbergRankThree.Artin.pos_eq _ (C.mem_pairs.1 h), CM.pos_det]; simp [Real.exp_log (modulus_pos g)]

namespace Choice
variable {c : Choice} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒱} {g : (Full D)ˣ} {α : Fin n → ℚ_[ℓ]} {s : ℝ}

variable (c 𝔊) in
structure Under : Prop where
  num : c.num = 𝔊.deep.num
  direction : c.HasDirection

theorem Under.le_farCount (u : c.Under 𝔊) {Y : Fin T.m → O.L.Sub Unit} (y : ∀ a, C.N.field (Y a)) (big : ∀ b, 1 ≤ modulus (g * (T.label b).1))
    (h : ∀ V, s ≤ ((T.toFar Y).config (CM.far O.W g V)).count Y) (z : α ≠ 0) : s ≤ c.farCount T g α (𝔊.leg C.N <| Y ·) := le_sub_comm.1 <| not_lt.1 fun l => by
  obtain ⟨β, d, z, l⟩ := u.direction.dense.exists_mem_open ((c.tame _).isOpen_farRank _ _ _ big _) ⟨α, z, l⟩
  obtain ⟨V, d⟩ := d z
  refine l.not_ge (le_sub_comm.1 ((h V).trans (le_trans ?_ (d.farCount_eq T _ big).ge)))
  unfold adic; rw [u.num]
  exact 𝔊.count_le C (T.toFar Y) y (.inl rfl) (by simp)

variable (k S 𝒱) in
theorem eventually_farCount {m : ℕ} {Y : C.Z → Fin m → O.L.Sub Unit} (cont : Continuous Y) (mem : ∀ z a, C.N.field (Y z a)) : ∀ᶠ 𝔊 in generalGround S 𝒱,
    ∀ {c : Choice}, c.Under 𝔊 → ∀ (T : Test k CM.Label Address) (e : Fin T.m → Fin m) {B}, (∀ a, Tends (remote C.Z) id (Y · (e a)) (B a)) → ∀ s > C.genericCount (T.toFar B),
      ∀ᶠ z in remote C.Z, ∀ g, (z, g⁻¹) ∈ C.pairs → ∃ α ≠ 0, c.farCount T g α (fun a => 𝔊.leg C.N (Y z (e a))) < s := by
  filter_upwards [C.eventually_count_adic (k := LegField C.N) S 𝒱 ∅ (.iUnion fun a => TopologicalSpace.isSeparable_range (continuous_pi_iff.1 cont a))
    (by rintro _ ⟨_, ⟨a, rfl⟩, z, rfl⟩; exact mem z a)] with 𝔊 h c u T e B t s l
  obtain ⟨⟨V, α, d⟩, r, l, rs⟩ := And.intro u.direction (exists_between l)
  obtain ⟨R, common⟩ := C.exists_common 1 (T.toFar B) (sub_pos.2 l) V
  filter_upwards [tendsto_comap.eventually_ge_atTop R, (Real.tendsto_exp_atTop.comp tendsto_comap).eventually (eventually_big T),
    (tendsto_finsetSum .univ fun a _ => (tends_iff tendsto_id).1 (t a)).eventually_lt_const (u := s - r) (by simpa)] with z far big near g m
  obtain ⟨δ, l⟩ := common (fun _ => ⟨g, 1, z, m⟩) fun _ => far
  have d : c.IsAlgebraicDirection ((V * CM.glQ δ.1).1 0) _ := d.mul δ.1.1
  refine ⟨_, d.ne, ?_⟩
  rw [d.farCount_eq T _ (big g (modulus_of_pair m))]; unfold adic; rw [u.num]
  refine (h (T.toFar B) _ (fun a => mem_iUnion.2 ⟨e a, z, rfl⟩) g _ (.inl rfl) (by simp)).trans_lt ?_
  replace l := (l 0).trans_eq' (Legs.countAt_congr _ (y := CM.far O.W g (V * CM.glQ δ.1)) (fun b => by
    simpa [CM.far, mul_assoc] using CM.family_unitOf O.W (T.degree_pos b) δ.1 (g * (T.label b).1) (V * CM.glQ δ.1) 1 (T.label b).2) z)
  exact lt_of_le_of_lt (sub_le_iff_le_add.1 (abs_le.1 (Config.dist_count_le ..)).2) ((add_lt_add_of_lt_of_le near l).trans_eq (by ring))

theorem Under.eventually_le (u : c.Under 𝔊) {Y : C.Z → Fin T.m → O.L.Sub Unit} (mem : ∀ z a, C.N.field (Y z a)) {B} (t : ∀ a, Tends (remote C.Z) id (Y · a) (B a))
    (l : s < C.genericCount (T.toFar B)) : ∀ᶠ z in remote C.Z, ∀ g, (z, g⁻¹) ∈ C.pairs → ∀ α ≠ 0, s ≤ c.farCount T g α (𝔊.leg C.N <| Y z ·) := by
  obtain ⟨r, sr, l⟩ := exists_between l
  filter_upwards [C.lt_countAt _ l, (Real.tendsto_exp_atTop.comp tendsto_comap).eventually (eventually_big T),
    (tendsto_finsetSum .univ fun a _ => (tends_iff tendsto_id).1 (t a)).eventually_lt_const (u := r - s) (by simpa)] with z far big near g m α
  refine u.le_farCount T C (mem z) (big g (modulus_of_pair m)) fun V => le_of_add_le_add_right (a := r - s) ?_
  exact (add_sub_cancel s r).trans_le ((far g V m).le.trans (neg_le_sub_iff_le_add.1 (abs_le.1 ((Config.dist_count_le ..).trans near.le)).1))

end Choice
end SteinbergForms.Local
