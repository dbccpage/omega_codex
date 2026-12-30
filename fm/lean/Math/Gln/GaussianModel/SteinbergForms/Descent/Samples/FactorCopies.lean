import Gln.GaussianModel.SteinbergForms.Descent.Samples.SliceSpecialisation

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {K F : Lin} [Tensor K] [Tensor F] {q h n s d : ℕ} {γ μ : ℝ}

section
variable {I J J' Q : Type} [DecidableEq I] [Preorder J] [Preorder J'] (C : CoinSiteAssignment K I)

def copies (g : Q → Equiv.Perm Site) (d : Pairwise fun i j => Disjoint (C.copy (g i)).all (C.copy (g j)).all) : CoinSiteAssignment K (Q × I) :=
  let D (p : Q × I) := C.copy (g p.1)
  ⟨fun p => (D p).sites p.2, fun p => (D p).spare p.2, fun p => C.μ p.2, fun p => (D p).swap p.2, fun p => (D p).countable _, fun p => (D p).disjoint _,
    fun ⟨i, k⟩ ⟨j, l⟩ n => by
      obtain rfl | e := eq_or_ne i j
      exacts [(C.copy (g i)).pairwise (by simpa using n), (d e).mono (Set.subset_iUnion_of_subset k le_rfl) (Set.subset_iUnion_of_subset l le_rfl)],
    fun _ => C.μ_pos _, fun _ => C.μ_le _, fun p => (D p).packing _, fun p => (D p).on_swap _⟩

theorem copy_map (g) (j : SitedFieldEmbedding K F) : (C.copy g).map j = (C.map j).copy g := by apply coins_ext <;> funext k <;> simp

theorem oper_copy_map {B} (ω : Oper K B J J') (g) (j : SitedFieldEmbedding K F) : (ω.map (perm g).toHom).map j.toHom = (ω.map j.toHom).map (perm g).toHom :=
  oper_ext (by simp) fun _ _ => rfl
end

variable [Complete K] [IsRich K] [Complete F] [IsRich F]

theorem sitesOf_copy (C : CoinSiteAssignment K (Coin h n s)) (g : Equiv.Perm Site) (R v) : sitesOf (g '' R) (C.copy g) v = g '' sitesOf R C v := by
  change _ ∪ _ = g '' (_ ∪ _); simp only [Set.image_union, Set.image_iUnion, CoinSiteAssignment.copy_sites]

theorem Slice.copy {C : CoinSiteAssignment K (Coin h n s)} {m Z R B ρ} {P P' : Class K} {ω : Oper K B _ _} (σ : Slice m γ Z R C P ω ρ) (p : 0 < γ) (g : Equiv.Perm Site)
    (u : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, P X → P' (perm g X)) :
    Nonempty (Slice m γ (g '' Z) (g '' R) (C.copy g) P' (ω.map (perm g).toHom) (ρ.map (MulSemiringAction.toRingHom _ _ g))) := by
  have i : (σ.G.map (perm g).toHom).In ((C.copy g).within P') := fun m S => ⟨CoinSiteAssignment.cls_copy (σ.isIn m S).1 g, u (σ.isIn m S).2⟩
  have st := (isHeavy_vertex_of_pos (.refl (Coin h n s)) univ univ p).stable
  have k (t) : (base γ (C.copy g)).h t (obj _ (σ.G.map (perm g).toHom)) = (base γ C).h t (obj C σ.G) := by
    rw [h_at (in_cls i) st, h_at (in_cls σ.isIn) st, CoinSiteAssignment.rank_copy (stable_on st _) (in_cls σ.isIn)]
  have total : ((ω.map (perm g).toHom).act (σ.G.map (perm g).toHom)).dg.total = (ω.act σ.G).dg.total := by
    rw [act_map, total_diagram, total_diagram]; simp only [Cx.h_map]
  refine ⟨_, σ.θ, g '' σ.unused, σ.infinite.image g.injective.injOn, Set.image_mono σ.subset, (Set.disjoint_image_iff g.injective).2 σ.apart,
    by simpa only [Set.image_iUnion, CoinSiteAssignment.copy_sites] using (Set.disjoint_image_iff g.injective).2 σ.fresh, i, fun m S => by
      simpa only [Set.image_union, Set.image_iUnion, Set.image_sdiff g.injective, CoinSiteAssignment.copy_sites] using On.image (σ.lies m S) g, σ.small,
    by simpa only [mass, k] using σ.pos, by simpa only [mass, dev, above, below, k] using σ.narrow, total ▸ σ.total_le,
    fun w' w => (sitesOf_copy C ..).symm ▸ on_smul (σ.liesOn w' w) g, by simpa [Rep.total] using σ.total, fun A a => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ B : Matrix _ _ (Op K), B.map (g • ·) = A := ⟨A.map (g⁻¹ • ·), by ext1; simp⟩
  rw [total, act_map]
  refine (rank_diagram_map (perm g)).trans ((σ.rank A fun w' w => ⟨fun n => (smul_eq_zero_iff_eq g).1 ((a w' w).1 n), (on_image_perm (g := g)).1 ?_⟩).trans ?_)
  · rw [g.image_compl, ← sitesOf_copy]; simpa using (a w' w).2
  · rw [← op_norm_smul g, smul_value]; rfl

local notation "up" => udiag (hyperfilter ℕ) K

theorem narrow {e : SitedFieldEmbedding K F} (T : Transports e) {L : Layout K (Vertex h n s)} {C : CoinSiteAssignment T.k (Coin h n s)} (S : Slow γ h s d) (hμ : C.μ = fun _ => μ)
    (pick : Fin h → Fin n) (hU : ∀ v, L.U v = sitesOf L.rest C v) (hS : L.shared = L.spare ∪ ⋃ k, C.sites k) {η : ℕ → ℝ} (t : Tendsto η atTop (𝓝 0))
    {Z : ℕ → Set Site} {B : ℕ → _} {ω : ∀ m, Oper T.k (B m) _ _} (o : ∀ m, CubeSample γ (η m) (Z m) C (ω m)) {W : Set Site} (swaps : ∀ k, C.spare k ⊆ L.rest)
    (sub : W ∪ ⋃ m, Z m ⊆ L.rest) (off : Disjoint (W ∪ ((⋃ m, Z m) ∪ L.spare)) C.all) (apart : Disjoint W ((⋃ m, Z m) ∪ L.spare))
    (key : ∀ g : Equiv.Perm Site, ∃ U, (∀ t, ((L.C t).map fun c => (g • c).map (up).toHom) ∈ adm U) ∧ ∃ M ≥ 0, ∀ m θ {G : Cx _ _},
      letI D := ((C.map T.const).map up).copy g
      letI E := ((((ω m).map T.const.toHom).map (up).toHom).map (perm g).toHom).act G
      |θ| ≤ 1 / 2 → G.In (D.within (On (g '' ((⋃ m, Z m) ∪ L.spare))ᶜ)) → (E.In fun v => On (U v)) ∧
        ∑ t, L.c t * E.dg.rank ((L.C t).map fun c => (g • c).map (up).toHom) ≤ M * (dev (base γ D) θ (obj D G) + η m * D.size G)) :
    L.Narrow e fun m => {ρ | Nonempty (Slice m γ (Z m) L.rest (C.map (e.comp T.const)) (C.tame (e.comp T.const) W ⊓ On ((⋃ m, Z m) ∪ L.spare)ᶜ)
      ((ω m).map (e.comp T.const).toHom) ρ)} := by
  intro q g R depth ε pε pw cR dR f hf
  have all : C.all ⊆ L.rest ∪ L.shared := Set.iUnion_subset fun k => by rw [hS]; sites [swaps k, Set.subset_iUnion C.sites k]
  obtain ⟨D, hD, eq⟩ : ∃ D : CoinSiteAssignment T.k (Fin q × Coin h n s), (D.μ = fun _ => μ) ∧ ∀ i, D.comap (sect i) = C.copy (g i) :=
    ⟨copies C g fun i j n => by simp only [all_copy]; exact (pw n).mono (Set.image_mono all) (Set.image_mono all), funext fun _ => congrFun hμ _, fun _ => rfl⟩
  have sh (i) : g i '' L.shared = g i '' L.spare ∪ ⋃ k, D.sites (i, k) := by
    rw [hS, Set.image_union, Set.image_iUnion]; exact congrArg (fun D : CoinSiteAssignment .. => _ ∪ ⋃ k, D.sites k) (eq i).symm
  have H : Frame (g · '' L.rest) (g · '' L.spare) (g · '' W) (g · '' ⋃ m, Z m) D := by
    refine ⟨fun i => ?_, fun i k => (congrArg (·.spare k) (eq i)).trans_le (Set.image_mono (swaps k)), fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩ <;>
      simp only [← sh, eq, all_copy, ← Set.image_union, Set.disjoint_image_iff (Equiv.injective _)]
    exacts [(L.countable.mono le_sup_left).image _, Set.image_mono sub, off, apart, pw]
  let ν := Σ (m : ℕ) (ρ : Fin q → Rep F (Vertex h n s)), ∀ i, Slice m γ (g i '' Z m) (g i '' L.rest) ((D.map (e.comp T.const)).comap (sect i))
    ((D.comap (sect i)).tame (e.comp T.const) (g i '' W) ⊓ On ((g i '' ⋃ m, Z m) ∪ g i '' L.spare)ᶜ) (((ω m).map (perm (g i)).toHom).map (e.comp T.const).toHom) (ρ i)
  have main : ∀ᶠ x : ν in comap Sigma.fst atTop, ∃ P : L.Power g R depth ε, ∀ A ∈ f,
      P.V.rank (A.map (·.map (up).toHom)) / P.V.total ≤ ‖value (arrows fun i => (x.2.1 i).f) (A.map (·.map e.toHom))‖ + ε := mem_iff_ultrafilter.2 fun l u =>
    H.eventually_power T S hD pick (fun i v => by rw [hU, eq, sitesOf_copy]) sh (tendsto_iff_comap.2 u) (t.comp (tendsto_iff_comap.2 u)) (fun x => (o x.1).err_pos)
      (ω := fun x i => (ω x.1).map (perm (g i)).toHom) (Z := fun x i => g i '' Z x.1) (fun x i => by rw [eq]; exact (o _).copy _)
      (fun _ _ => Set.image_mono (Set.subset_iUnion ..)) (fun i => by
        obtain ⟨U, a, M, p, k⟩ := key (g i)
        rw [show ((D.map T.const).map up).comap (sect i) = ((D.comap (sect i)).map T.const).map up from rfl, eq, copy_map, copy_map, ← Set.image_union]
        exact ⟨U, a, M, p, fun x => by rw [oper_copy_map, oper_copy_map]; exact k x.1⟩) (·.2.2) cR dR hf depth pε
  filter_upwards [eventually_comap.1 main] with m k ρ σ
  refine k ⟨m, fun i => (ρ i).map (MulSemiringAction.toRingHom _ _ (g i)), fun i => Nonempty.some ?_⟩ rfl
  rw [show (D.map (e.comp T.const)).comap (sect i) = (D.comap (sect i)).map (e.comp T.const) from rfl, eq, copy_map, oper_copy_map, ← Set.image_union, ← Equiv.image_compl]
  exact (σ i).some.copy S.pos _ fun _ _ _ x => ⟨plain_perm x.1 _ fun _ _ _ y => ⟨CoinSiteAssignment.cls_copy y.1 _, (g i).image_compl _ ▸ On.image y.2 _⟩, On.image x.2 _⟩

end SteinbergForms.Descent.Sample
