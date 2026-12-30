import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.NearlyInvariant
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.Foundations.Galois.Compositum
import Mathlib.Order.Filter.Cocardinal

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Cover Equiv

variable {τ : Scale} {F : Lin} [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Polys τ F} {𝔸 : Type} {A B : Angle × 𝔸 → F.Sub ι}
  {k : SubField F}

instance instCountableInterFilterCocountable_gaussianModel_2 : CountableInterFilter (cocountable : Filter 𝔸) :=
  ⟨fun S c h => by simp only [mem_cocountable] at h ⊢; rw [Set.compl_sInter, Set.sUnion_image]; exact c.biUnion h⟩

theorem cocountable_le : (cocountable : Filter 𝔸) ≤ cofinite := fun _ h => mem_cocountable.2 (Set.Finite.countable h)

theorem eventually_eq_lim {f : Angle × 𝔸 → ℝ} {c} (h : Tendsto f (most 𝔸) (𝓝 c)) : ∀ᶠ a in cocountable, ∀ θ, f (θ, a) = c := by
  filter_upwards [eventually_countable_forall.2 fun n : ℕ =>
    (eventually_most.1 (Metric.tendsto_nhds.1 h _ (Nat.one_div_pos_of_nat (n := n)))).filter_mono cocountable_le] with a h θ
  exact eq_of_forall_dist_le fun ε p => have ⟨n, l⟩ := exists_nat_one_div_lt p; ((h n θ).trans l).le

theorem eventually_continuous (h : Steady A) : ∀ᶠ a in cocountable, Continuous fun θ => A (θ, a) := by
  choose δ e p using fun n : ℕ => ((h _ (Nat.one_div_pos_of_nat (n := n))).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_countable_forall.2 fun n => (e n).filter_mono cocountable_le] with a h
  exact Metric.continuous_iff.2 fun θ ε q => have ⟨n, l⟩ := exists_nat_one_div_lt q; ⟨_, p n, fun _ d => (h n _ _ d.le).trans_lt l⟩

theorem _root_.RankTwoForms.IsPart.exists_into (h : IsPart k) {V : Set Site} (c : V.Countable) (v : V.Infinite) (ι : Type) [Finite ι] :
    ∃ C : Set (F.Sub ι), C.Countable ∧ (∀ X ∈ C, k X ∧ On V X) ∧ ∀ {X : F.Sub ι} {T : Set Site}, k X → T.Countable → ∀ ε > 0,
      ∃ u : Perm Site, u '' T ⊆ V ∧ ∃ Y ∈ C, dist (perm u X) Y < ε := by
  obtain ⟨D, d, l, f, dense⟩ := h.exists_dense
  have := (d ι).to_subtype
  choose S s o using fun X : {X : F.Sub ι | D X} => f X.2
  choose G a b using fun X => exists_positions (s X) c v
  refine ⟨.range fun x : _ × ℕ => perm (G x.1 x.2) x.1.1, Set.countable_range _,
    Set.forall_mem_range.2 fun x => ⟨k.perm_mem _ (l x.1.2), On.mono (On.image (o _) _) (a ..)⟩, fun x t ε p => ?_⟩
  obtain ⟨g, Y, y, e⟩ := dense x ε p
  obtain ⟨u, -, m⟩ := exists_perm_into Set.countable_empty (t.union ((s ⟨Y, y⟩).image g).countable) v (Set.empty_disjoint _)
  rw [Set.empty_union, Set.image_union, Set.union_subset_iff, ← Set.image_comp] at m
  obtain ⟨n, b⟩ := b ⟨Y, y⟩ (u * g) m.2
  exact ⟨u, m.1, _, ⟨(⟨Y, y⟩, n), rfl⟩, by dsimp only; rwa [On.congr (o ⟨Y, y⟩) b, perm_mul, Emb.dist_eq]⟩

def Settled (𝓔 : Set (SubField F)) (X : Angle → F.Sub ι) : Prop := (∀ θ, rk (X θ) = rk (X 0)) ∧
  ∀ δ, (∀ θ θ', dist (X θ) (X θ') ≤ δ) → ∀ E ∈ 𝓔, ∀ η > 0, ∃ U, E U ∧ dist (X 0) U < 5 * δ + η

theorem Settled.of_near {𝓔} {X : Angle → F.Sub ι} (h : ∀ ε > 0, ∃ u Y, Settled 𝓔 Y ∧ ∀ θ, dist (perm u (X θ)) (Y θ) ≤ ε) : Settled 𝓔 X := by
  refine ⟨fun θ => eq_of_forall_dist_le fun ε p => ?_, fun δ l E m η p => ?_⟩
  · obtain ⟨u, Y, s, d⟩ := h _ (half_pos p)
    have e θ := abs_le.1 ((abs_rk_sub_le ..).trans (d θ))
    simp only [Emb.rk_eq] at e
    exact abs_le.2 (by constructor <;> linarith [e θ, e 0, s.1 θ])
  obtain ⟨u, Y, s, d⟩ := h (η / 12) (by positivity)
  obtain ⟨U, a, b⟩ := s.2 (δ + η / 6) (fun θ θ' => by
    linarith [dist_triangle4 (Y θ) (perm u (X θ)) (perm u (X θ')) (Y θ'), d θ, d θ', l θ θ', dist_comm (Y θ) (perm u (X θ)), (perm u).dist_eq (X θ) (X θ')])
    E m (η / 12) (by positivity)
  exact ⟨_, E.perm_mem u⁻¹ a, by rw [← (perm u).dist_eq, perm_perm_inv]; linarith [dist_triangle (perm u (X 0)) (Y 0) U, d 0]⟩

variable [Zero 𝔸] {Z : Cover 𝒜 𝔸}

theorem Ground.mem_image {a v} (E : Ground Z a) {X : F.Sub (Fin v × ι)} {y} :
    y ∈ ((E.D v).left ι).image X ↔ ((E.D v).inv (E.isAt v).bijective).left ι y ∈ X :=
  Lin.Map.mem_image.trans ⟨by rintro ⟨x, m, rfl⟩; simpa, fun m => ⟨_, m, by simp⟩⟩

def Good (𝓔 : ∀ a, Set (Ground Z a)) (A : Angle × 𝔸 → F.Sub ι) : Prop := ∃ b J, Z.Taylor b A J ∧ ∀ a, ∀ E ∈ 𝓔 a, E.Has J

namespace Good
variable {𝓔 : ∀ a, Set (Ground Z a)}

theorem rotate (φ) : Good 𝓔 A → Good 𝓔 fun z => A (z.1 + φ, z.2) := fun ⟨_, _, h, m⟩ => ⟨_, _, h.rotate φ, fun a E e _ _ => m a E e _ _⟩

theorem copy {S : Set Site} {g : Perm Site} (c : S.Countable) (o : ∀ z, On S (A z)) (d : Disjoint 𝒜.sites (g '' S)) :
    Good 𝓔 A → Good 𝓔 fun z => perm g (A z) := fun ⟨b, J, h, m⟩ => by
  obtain ⟨u, f, e⟩ := Site.exists_glue₂ 𝒜.countable (c.mono (Set.sdiff_subset (t := 𝒜.sites))) 1 g Set.disjoint_sdiff_right
    (d.mono (by simp) (Set.image_mono Set.sdiff_subset))
  simp only [← On.congr (On.inter (o _) (h.sections.off _)) e]
  refine ⟨_, _, h.perm f, fun a E x v θ => ?_⟩
  simpa only [Lin.Map.image, Hom.map_relImage, On.fixed (Class.HasMap.left (α := ι) (E.isAt v).on_graph) f] using E.field.perm_mem u (m a E x v θ)

variable [Infinite 𝔸]

theorem const {X : F.Sub ι} (o : On 𝒜.sitesᶜ X) (m : ∀ a, ∀ E ∈ 𝓔 a, E.field X) : Good 𝓔 fun _ => X := ⟨_, _, .const o, fun a E e v _ => by
  convert E.field.right (κ := Fin v) (m a E e)
  exact le_antisymm (Lin.Map.image_le_iff.2 fun _ x => Lin.Map.mem_preimage.2 (left_mem_right (On.indep_compl (E.isAt v).on_graph o) x))
    fun _ x => E.mem_image.2 (left_mem_right (On.indep_compl (Class.HasMap.inv (E.isAt v).on_graph _) o) x)⟩

theorem inf : Good 𝓔 A → Good 𝓔 B → Good 𝓔 fun z => A z ⊓ B z := fun ⟨_, _, h, m⟩ ⟨_, _, h', m'⟩ => ⟨_, _, h.inf h', fun a E e v θ => by
  convert E.field.inf (m a E e v θ) (m' a E e v θ); ext; simp only [E.mem_image, Lin.Sub.mem_inf]⟩

theorem map (f : Mat ι κ) : Good 𝓔 A → Good 𝓔 fun z => (A z).map f := fun ⟨_, _, h, m⟩ => ⟨_, _, h.map f, fun a E e v θ => by
  convert E.field.map (f := f.right _) (m a E e v θ) using 1; ext; simp only [Lin.Map.mem_image, Lin.Sub.mem_map, exists_exists_and_eq_and, Pure.left_comm]⟩

theorem comap (f : Mat κ ι) : Good 𝓔 A → Good 𝓔 fun z => (A z).comap f := fun ⟨_, _, h, m⟩ => ⟨_, _, h.comap f, fun a E e v θ => by
  convert E.field.comap (f := f.right _) (m a E e v θ) using 1; ext; simp only [E.mem_image, Lin.Sub.mem_comap, Pure.left_comm]⟩

theorem finsetInf {α : Type} {A : α → Angle × 𝔸 → F.Sub ι} (h : ∀ i, Good 𝓔 (A i)) (s : Finset α) : Good 𝓔 fun z => s.inf (A · z) := by
  classical
  induction s using Finset.induction with
  | empty => exact const (Class.top _) fun _ _ _ => Class.top _
  | insert i s _ ih => simpa only [Finset.inf_insert] using (h i).inf ih

theorem eventually_settled_of_good : Good 𝓔 A → ∀ᶠ a in cocountable, Settled (Ground.field '' 𝓔 a) fun θ => A (θ, a) := fun ⟨b, J, h, m⟩ => by
  obtain ⟨e, dense⟩ := TopologicalSpace.exists_dense_seq Angle
  have t (n) : ∃ c, Tendsto (fun z => dist (A z) (A (z.1 + e n, z.2))) (most 𝔸) (𝓝 c) := by
    simpa only [dist_eq_rk] using ⟨_, (h.sup (h.rotate (e n))).sections.tendsto.sub (h.inf (h.rotate (e n))).sections.tendsto⟩
  choose c t using t
  filter_upwards [eventually_eq_lim h.sections.tendsto, eventually_countable_forall.2 fun n => eventually_eq_lim (t n),
    eventually_countable_forall.2 fun r : ℚ × ℚ => eventually_imp_distrib_left.2 fun n => eventually_imp_distrib_left.2 fun p =>
      (exists_near_value (δ := r.1) (η := r.2) h n p).filter_mono cocountable_le] with a r d near
  refine ⟨fun θ => (r θ).trans (r 0).symm, ?_⟩
  rintro δ l _ ⟨E, x, rfl⟩ η p
  obtain ⟨⟨s, s0, s1⟩, u, u0, u1⟩ := And.intro (exists_rat_btwn (show δ < δ + η / 9 by linarith)) (exists_rat_btwn (show 0 < η / 9 by linarith))
  refine (near (s, u) ?_ u0 E (m a E x)).imp fun _ h => ⟨h.1, h.2.trans (by dsimp only; linarith)⟩
  obtain ⟨ρ, w, q⟩ := ((h.sections.steady ((s - δ) / 2) (by linarith)).and self_mem_nhdsWithin).exists
  obtain ⟨N, cover⟩ := isCompact_univ.elim_finite_subcover (fun n => Metric.ball (e n) ρ) (fun _ => Metric.isOpen_ball)
    fun φ _ => Set.mem_iUnion.2 (dense.exists_dist_lt φ q)
  filter_upwards [w, N.eventually_all.2 fun n _ => eventually_most.1 ((t n).eventually_le_const (u := (s + δ) / 2) (by linarith [d n 0, l 0 (0 + e n)]))] with a w y θ θ'
  obtain ⟨n, i, z⟩ := Set.mem_iUnion₂.1 (cover (Set.mem_univ (θ' - θ)))
  linarith [dist_triangle_right (A (θ, a)) (A (θ', a)) (A (θ + e n, a)), y n i θ, w θ' (θ + e n) (by rw [dist_eq_norm, ← sub_sub, ← dist_eq_norm]; exact le_of_lt z)]

end Good

variable [Infinite 𝔸] {I : Type} [Countable I] {A : I → Angle × 𝔸 → F.Sub ι}

theorem settled_expr {𝓔 : ∀ a, Set (Ground Z a)} (part : IsPart k) (l : ∀ a, ∀ E ∈ 𝓔 a, k ≤ E.field) (h : ∀ i, Good 𝓔 (A i))
    (f : ∀ i, ∃ S : Set Site, S.Finite ∧ ∀ z, On S (A i z)) (κ : Type) [Finite κ] (n : ℕ) :
    ∀ᶠ a in cocountable, ∀ (p : Fin n → Perm Site) (g : Fin n → I) (R : F.Sub (_ ⊕ κ)), k R →
      Settled (Ground.field '' 𝓔 a) fun θ => R.relImage (.pi fun j => perm (p j) (A (g j) (θ, a))) := by
  choose S s o using f
  obtain ⟨V, c, v, d⟩ := exists_infinite_off 𝒜.countable
  choose G into all using fun i => exists_positions (s i) c v
  obtain ⟨C, count, mem, dense⟩ := part.exists_into c v (Fin n × ι ⊕ κ)
  have good (x : Fin n → I × ℕ) (R) (m : R ∈ C) : Good 𝓔 fun z => R.relImage (.pi fun j => perm (G (x j).1 (x j).2) (A (x j).1 z)) :=
    (((Good.finsetInf (fun j => ((h (x j).1).copy (s _).countable (o _) (d.mono_right (into _ (x j).2))).comap _) _).comap _).inf
      (.const (On.compl (mem R m).2 d) fun a E e => l a E e (mem R m).1)).map _
  filter_upwards [eventually_countable_forall.2 fun x => (eventually_countable_ball count).2 fun R m => (good x R m).eventually_settled_of_good] with a h p g R r
  refine .of_near fun ε pos => ?_
  obtain ⟨u, l, Y, y, e⟩ := dense r (Set.countable_iUnion fun j => ((s (g j)).image (p j)).countable) ε pos
  choose m b using fun j => all (g j) (u * p j) (by rw [Perm.coe_mul, Set.image_comp]; exact (Set.image_mono (Set.subset_iUnion (fun j => p j '' S (g j)) j)).trans l)
  refine ⟨u, _, h (fun j => (g j, m j)) Y y, fun θ => ?_⟩
  simp only [Hom.map_relImage, Lax.map_pi, On.congr (o ..) (b _), perm_mul]
  exact (dist_relImage ..).trans (by simpa using e.le)

theorem hasRoots_orbit [Complete F] (part : IsPart k) (rich : k.Rich) {b : I → ℝ} {J : I → Jet F ι} (h : ∀ i, Z.Taylor (b i) (A i) (J i))
    (f : ∀ i, ∃ S : Set Site, S.Finite ∧ ∀ z, On S (A i z)) : ∀ᶠ a in cocountable, (∀ i θ, old k (A i (θ, a))) → ∀ E : Ground Z a, k ≤ E.field →
      (∀ i, E.Has (J i)) → E.field.HasRoots (k.adjoin fun x : I × Angle => A x.1 (x.2, a)) := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨e, dense⟩ := TopologicalSpace.exists_dense_seq Angle
  replace dense := (denseRange_id (X := I)).prodMap dense
  have s := settled_expr (A := fun (x : I × ℕ) z => A x.1 (z.1 + e x.2, z.2)) (𝓔 := fun a => {E : Ground Z a | k ≤ E.field ∧ ∀ i, E.Has (J i)}) part
    (fun _ _ => And.left) (fun x => .rotate _ ⟨_, _, h x.1, fun _ _ m => m.2 _⟩) fun x => (f x.1).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩
  filter_upwards [eventually_countable_forall.2 fun n => s (Fin n × ι) n, eventually_countable_forall.2 fun n : ℕ × ℕ => s (Fin n.1) n.2,
    eventually_countable_forall.2 fun i => eventually_continuous (h i).sections.steady] with a tests near c o E l has
  let B (x : I × Angle) := A x.1 (x.2, a)
  have cB : Continuous B := continuous_prod_of_discrete_left.2 c
  obtain ⟨ρ, fix, move⟩ := (PAction.trivial (Multiplicative Angle) k).exists_adjoin (A := B) (fun θ x => (x.1, θ.toAdd + x.2)) (by simp)
    (fun _ _ _ => by simp [add_assoc, add_left_comm]) (fun _ => cB.comp (continuous_const.prodMk (continuous_toAdd.add continuous_const))) fun θ =>
    .of_dense dense cB (cB.comp (by fun_prop)) (.of_pi fun n p g K m => by
      have e X : (relOfMat 1 ⊓ K.comap .fst).relImage X = X ⊓ K := by ext; simp
      simpa only [e, zero_add] using! (tests n p g (relOfMat 1 ⊓ K.comap .fst) (k.inf (by simp) (k.comap m))).1 θ.toAdd)
  have g := ρ.toAction.isGalois.ext (k.adjoin B).incl
  rw [SubField.range_incl] at g
  refine g.hasRoots_self (rich.hasPackingsAndSwaps_of_le_of_le (fun _ _ X x => ?_) (g.le.trans (SubField.adjoin_le.2 ⟨le_baseConstantPart, fun x => o x.1 x.2⟩))) ?_
  · obtain ⟨Y, rfl⟩ := (k.adjoin B).exists_incl (SubField.adjoin_const x)
    exact ⟨Y, (Action.fixed_apply _).2 fun θ => (k.adjoin B).incl.eq_iff.1 (by rw [PAction.incl_toAction, fix θ x]; rfl), rfl⟩
  rintro κ _ _ ⟨Y, y, rfl⟩
  have x := (k.adjoin B).incl_mem (Y.reindex (Finite.equivFin κ))
  have inv θ := congrArg ((k.adjoin B).incl ·) ((Action.fixed_apply _).1 (Class.reindex _ (e := Finite.equivFin κ) y) θ)
  simp only [PAction.incl_toAction] at inv
  rw [← Class.reindex_iff _ (e := Finite.equivFin κ), ← Lax.map_reindex]
  generalize (k.adjoin B).incl (Y.reindex (Finite.equivFin κ)) = X at x inv ⊢
  refine (E.field.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨n, p, g, R, r, d⟩ := SubField.exists_expr_pi ((SubField.adjoin_dense dense cB).ge x) (ε := ε / 12) (by positivity)
  have m : k.adjoin B (.pi fun j => perm (p j) (B (Prod.map id e (g j)))) := Class.pi _ fun _ => SubField.perm_mem _ _ (k.adjoin_self B _)
  have close θ : dist X (R.relImage (.pi fun j => perm (p j) (A (g j).1 (θ + e (g j).2, a)))) < ε / 12 := by
    rw [← (ρ (.ofAdd θ)).dist_eq x (Class.relImage _ (SubField.adjoin_const r) m), inv, PHom.map_relImage _ (SubField.adjoin_const r) m, fix _ r,
      PHom.map_pi _ fun _ => SubField.perm_mem _ _ (k.adjoin_self B _)] at d
    simpa only [(ρ _).map_perm _ (k.adjoin_self B _), move] using! d
  obtain ⟨U, u, w⟩ := (near (_, n) p g R r).2 (ε / 6) (fun θ θ' => (dist_triangle_left _ _ X).trans ((add_lt_add (close θ) (close θ')).le.trans_eq (by ring))) _ ⟨E, ⟨l, has⟩, rfl⟩
    (ε / 12) (by positivity)
  exact ⟨U, u, ((dist_triangle ..).trans_lt (add_lt_add (close 0) w)).trans_eq (by ring)⟩

end RankTwoForms.Integers.Orbits.Galois
