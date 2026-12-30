import Gln.GaussianModel.RationalPoints.SquareVolumes.CupProductNumbers
import Gln.GaussianModel.RationalPoints.SquareVolumes.PackedAxes
import Gln.GaussianModel.RationalPoints.SharpPoints.Limit

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Topology Herm Rules Sum Sheaf
open Function (update apply_update comp_apply)
open Point hiding push
variable {k : Type} [Field k] [Ground k] {I ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L L' : Lin} [World L] [World L'] [Sheaves L]
  [Places L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] {Λ : Flat c L'}
  [Λ.emb.KeepsScalars k] {n : ℕ} (e : Presentation (line (k := k)))

omit [Ground k] [Finite ι] in
theorem mem_span_prod {u : Fin n → ι → k} (h : ∀ j, u j ≠ 0) (x) :
    x ∈ k ∙ (fun s : Fin n → ι => ∏ j, u j (s j)) ↔ ∀ j s, (fun a => x (update s j a)) ∈ k ∙ u j := by
  have p (j) (s : Fin n → ι) : (fun a => ∏ l, u l (update s j a l)) ∈ k ∙ u j := Submodule.mem_span_singleton.2
    ⟨∏ l ∈ .univ \ {j}, u l (s l), funext fun a => by simp [apply_update u, Finset.prod_update_of_mem, mul_comm]⟩
  refine ⟨fun m j s => ?_, fun m => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m; exact Submodule.smul_mem _ a (p j s)
  choose a ne using fun j => Function.ne_iff.1 (h j)
  let r := x a / ∏ j, u j (a j)
  suffices ∀ (t : Finset (Fin n)) (s : Fin n → ι), (∀ j ∉ t, s j = a j) → r * ∏ j, u j (s j) = x s from
    Submodule.mem_span_singleton.2 ⟨r, funext fun s => this .univ s (by simp)⟩
  intro t
  induction t using Finset.induction with
  | empty => intro s e; obtain rfl : s = a := funext fun j => e j (by simp); exact div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => ne j)
  | insert j t _ i =>
    intro s e
    obtain ⟨b, q⟩ := Submodule.mem_span_singleton.1 (sub_mem (Submodule.smul_mem _ r (p j s)) (m j s))
    obtain rfl : b = 0 := eq_zero_of_ne_zero_of_mul_right_eq_zero (ne j) ((congrFun q (a j)).trans (sub_eq_zero.2 (i (update s j (a j)) (by grind))))
    simpa [sub_eq_zero] using (congrFun q (s j)).symm

variable (n) in
def blockTwoMatrix : Herm (Fin n ⊕ Fin n) := ∑ j, 2 • square (Pi.single (inl j) 1 + Pi.single (inr j) 1)

theorem twos_apply_eq (j l) : let t : ℂ := if j = l then 2 else 0
    blockTwoMatrix n (inl j) (inl l) = t ∧ blockTwoMatrix n (inl j) (inr l) = t ∧ blockTwoMatrix n (inr j) (inr l) = t := by
  by_cases h : j = l <;> simp [blockTwoMatrix, Pi.single_apply, h, map_ofNat]

theorem pull_product {X : Type} [Variety k X] {L : Lin} [Module k L.M] [Linear k L] (R : LPoint X L) [R.Full] {u : Fin n → X → Fin 4 → k}
    (b : ∀ j, Subbundle fun p => k ∙ u j p) (h : ∀ j p, u j p ≠ 0) :
    R (fun p => k ∙ fun s : Fin n → Fin 4 => ∏ j, u j p (s j)) = product fun j => R fun p => k ∙ u j p := by
  obtain ⟨f, e⟩ : ∃ f : Matrix ((Fin n × (Fin n → Fin 4)) × Fin 4) (Fin n → Fin 4) k, ∀ {V : Type} [AddCommGroup V] [Module k V] (x : _ → V) (a),
      act f x a = x (update a.1.2 a.1.1 a.2) := ⟨.of fun a s => if update a.1.2 a.1.1 a.2 = s then 1 else 0, by simp [act_eq]⟩
  rw [R.comap_eq f (.subbundle_familySum fun a => b a.1) (Vect.of_prod b).1 fun p v => by simp [mem_span_prod (h · p), e], R.apply_dpi_eq_pi fun a : Fin n × _ => b a.1]
  ext; simp [product, e]

theorem poly_twos_eq_germRank_product {l : Filter I} {A : Fin n ⊕ Fin n → I → L'.Sub (Fin 4)} : poly k l A (blockTwoMatrix n) =
    rankGerm (product fun j => mix e.f (point k l A fun p => e.E₁ (p (inl j))) (point k l A fun p => e.E₂ (p (inr j)))) := by
  have b (j) : Subbundle fun p : Fin n ⊕ Fin n → M k => k ∙ coord (p (inl j) + p (inr j)) := Subbundle.line.comp fun p : Fin n ⊕ Fin n → M k => p (inl j) + p (inr j)
  obtain ⟨s, q⟩ := Vect.of_prod b
  rw [poly_eq s (q.trans ?_), pull_product _ b fun _ _ => coord_ne_zero _]
  · refine congrArg (fun X => rankGerm (product X)) (funext fun j => ?_)
    have := (point k l A).pres_eq (φ := (· (inl j))) (ψ := (· (inr j))) (by fun_prop) (by fun_prop) (Subbundle.line.comp fun p : M k × M k => p.1 + p.2) e.toPres
    exact this
  rw [blockTwoMatrix, ← Finset.sum_neg_distrib, Vect.L_sum]
  exact Finset.prod_congr rfl fun j _ => by rw [← Vect.of_line]; simp [line]

theorem Sharps.exists_product {P Q : Fin n → Point k L'} (h : Sharps Λ (Sum.elim P Q)) : ∃ w, ∀ F G : Axis c, Axes P Q F G → w ≤ F.width → w ≤ G.width →
    F.width * G.width * rk (product fun j => mix e.f (Λ.Γ F (P j e.E₁)) (Λ.Γ G (Q j e.E₂))) = bulk P Q (blockTwoMatrix n) F.width G.width + corner Λ P Q (blockTwoMatrix n) := by
  by_contra! q
  choose F G a x y q using q
  have a : WidthsTendstoAtTop P Q atTop F G := ⟨a, tendsto_atTop_mono x tendsto_id, tendsto_atTop_mono y tendsto_id⟩
  have v := h.volume_eq a (blockTwoMatrix n)
  have b (j) := e.toPres.bundle₁.comp fun p : Fin n → M k => p j
  have b' (j) := e.toPres.bundle₂.comp fun p : Fin n → M k => p j
  have u (j) := ((a.lined h).point_comp inl (b j)).trans (h.left.point_eq a.left (b j))
  have u' (j) := ((a.lined h).point_comp inr (b' j)).trans (h.right.point_eq a.right (b' j))
  simp only [volume, poly_twos_eq_germRank_product e, u, u', h.left.on_distinct_sites.joint.pi_apply _ e.toPres.bundle₁, h.right.on_distinct_sites.joint.pi_apply _ e.toPres.bundle₂, product, mix,
    ← germ_left, ← germ_right, ← germ_sup, ← germ_kcomap, ← germ_comap, ← germ_inter, germRank_germ] at v
  exact (Germ.coe_eq.1 v).exists.elim q

theorem Sharps.volume_twos_eq_pairing_formula {P Q : Fin n → Point k L'} (h : Sharps Λ (Sum.elim P Q)) (w w') : bulk P Q (blockTwoMatrix n) w w' + corner Λ P Q (blockTwoMatrix n) =
    (w - 2 * ∑ j, ((P j).pairing (P j)).re) * (w' - 2 * ∑ j, ((Q j).pairing (Q j)).re) -
      4 * ∑ j, ∑ l, ((P j).pairing (P l) * (Q l).pairing (Q j) + Ω Λ (P j) (P l) (Q j) (Q l)).re := by
  have a : degree P (block inl (blockTwoMatrix n)) = 2 * ∑ j, ((P j).pairing (P j)).re := by
    simp [Sharp.degree_eq fun j => (h.left.sharp j).toSharp, twos_apply_eq, apply_ite Complex.re, Finset.mul_sum]
  have b : degree Q (block inr (blockTwoMatrix n)) = 2 * ∑ j, ((Q j).pairing (Q j)).re := by
    simp [Sharp.degree_eq fun j => (h.right.sharp j).toSharp, twos_apply_eq, apply_ite Complex.re, Finset.mul_sum]
  have i : index Λ P Q (fun j l => blockTwoMatrix n (inl j) (inr l)) = 4 * ∑ j, ∑ l, ((P j).pairing (P l) * (Q l).pairing (Q j) + Ω Λ (P j) (P l) (Q j) (Q l)).re := by
    simp only [index, ← Complex.re_sum, ← Complex.re_ofReal_mul]; congr 1
    simp [twos_apply_eq, apply_ite (starRingEnd ℂ), map_ofNat, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [bulk, h.corner_eq, a, b, i]; ring

theorem rk_product_congr (F G : Axis c) {R T : Fin n ⊕ Fin n → Point k L} (o : ∀ j, On (F.sites ∪ G.sites)ᶜ (R j line)) (o' : ∀ j, On (F.sites ∪ G.sites)ᶜ (T j line))
    (i : OnDistinctSites R) (i' : OnDistinctSites T) (s : ∀ j, Same (T j) (R j)) : rk (product fun j => mix e.f (F.Γ (T (inl j) e.E₁)) (G.Γ (T (inr j) e.E₂))) =
      rk (product fun j => mix e.f (F.Γ (R (inl j) e.E₁)) (G.Γ (R (inr j) e.E₂))) := by
  obtain ⟨b, fix, q⟩ := exists_perm (F.countable.union G.countable) o o' i i' s
  refine .trans ?_ ((perm b).rk_eq _)
  simp only [q, product, mix, Hom.map_inter, Hom.map_comap, Hom.map_kcomap, Hom.map_sup, Lax.map_left, Lax.map_right,
    F.perm_Γ fun s m => fix s (.inl m), G.perm_Γ fun s m => fix s (.inr m), hom_apply]

theorem to_product {X : Fin n → ℕ → L.Sub e.ι} {X' : Fin n → ℕ → L.Sub e.κ} {Y : Fin n → L'.Sub e.ι} {Y' : Fin n → L'.Sub e.κ} (t : ∀ j, Λ.To (X j) (Y j))
    (t' : ∀ j, Λ.To (X' j) (Y' j)) : Λ.To (fun r => product fun j => mix e.f (X j r) (X' j r)) (product fun j => mix e.f (Y j) (Y' j)) :=
  Limit.To.inter fun j => .inter fun s => ((((t j).left e.κ).sup ((t' j).right e.ι)).limit_scalarComap e.f).comap (.pull (update s j))

theorem sites_apart {A A' S S' B T T' : Set Site} (a : A ⊆ S) (a' : A' ⊆ S') (s : Disjoint S S') (t : Disjoint T (B ∪ S ∪ S')) (t' : Disjoint T' (B ∪ S ∪ S' ∪ T)) :
    Disjoint (A ∪ T) (A' ∪ T') ∧ (B ∪ S ∪ S') \ (A ∪ A') ⊆ (A ∪ T ∪ (A' ∪ T'))ᶜ ∧ S \ A ⊆ (A ∪ T)ᶜ ∧ S' \ A' ⊆ (A' ∪ T')ᶜ ∧ S' ⊆ Tᶜ ∧ A ∪ T ⊆ T'ᶜ ∧ S \ A ⊆ T'ᶜ := by
  simp only [Set.disjoint_left, Set.subset_def, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff] at *
  and_intros <;> grind

variable {S : Set Site} {g : Equiv.Perm Site} (s : S.Countable) (sub : c.σ.sites ⊆ S) (dis : Disjoint S (g '' S))
include s sub dis

theorem exists_packed {B : Set Site} (b : B.Countable) {w w' : ℕ} (p : 0 < w) (p' : 0 < w') : ∃ F G : Axis c, F.width = w ∧ G.width = w' ∧
    Disjoint F.sites G.sites ∧ (B ∪ S ∪ g '' S) \ (c.σ.sites ∪ g '' c.σ.sites) ⊆ (F.sites ∪ G.sites)ᶜ ∧
    ∀ {Y : Fin n → L.Sub e.ι} {Y' : Fin n → L.Sub e.κ}, (∀ j, (c.Alg ⊓ Bdl ⊓ On (S \ c.σ.sites)) (Y j)) → (∀ j, (c.Alg ⊓ Bdl ⊓ On (S \ c.σ.sites)) (Y' j)) →
      rk (unpacked e.f (fun j => c.σ.Γ w (sheaf (Y j))) fun j => perm g (c.σ.Γ w' (sheaf (Y' j)))) =
        w * w' * rk (product fun j => mix e.f (F.Γ (Y j)) (G.Γ (perm g (Y' j)))) := by
  have t := (b.union s).union (s.image g)
  obtain ⟨f, rfl, d⟩ := Rules.exists_frame c p t
  obtain ⟨f', rfl, d'⟩ := Rules.exists_frame c p' ((t.union f.countable).preimage g.injective)
  let F : Axis c := ⟨f, 1⟩
  let G : Axis c := ⟨f', g⟩
  have x : F.sites = c.σ.sites ∪ f.S := by simp [Axis.sites_eq, Axis.σ, Axis.S, F]
  have y : G.sites = g '' c.σ.sites ∪ G.S := G.sites_eq
  have z : F.S = f.S := by simp [Axis.S, F]
  have d' : Disjoint G.S _ := Set.disjoint_image_left.2 d'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := sites_apart sub (Set.image_mono sub) dis d d'
  rw [← x] at h₁ h₂ h₃ h₆
  rw [← y] at h₁ h₂ h₄
  rw [← Set.image_sdiff g.injective] at h₄
  refine ⟨F, G, rfl, rfl, h₁, h₂, fun {Y Y'} a a' => ?_⟩
  have o (j) : F.Off (Y j) := ⟨(a j).1.1, On.mono (a j).2 h₃⟩
  have o' (j) : G.Off (perm g (Y' j)) := ⟨c.alg_perm.2 (a' j).1.1, On.mono (On.image (a' j).2 g) h₄⟩
  have u (j) : F.σ.Γ F.n (sheaf (Y j)) = c.σ.Γ f.k (sheaf (Y j)) := by simp [Axis.σ, Sections.copy_Γ, F]
  have v (j) : G.σ.Γ G.n (sheaf (perm g (Y' j))) = perm g (c.σ.Γ f'.k (sheaf (Y' j))) := by simp [Axis.σ, Sections.copy_Γ, G]
  simp only [← u, ← v, F.sections_eq_factorSubspace (o _) (a _).1.2, G.sections_eq_factorSubspace (o' _) ((subbundle_perm_iff g).2 (a' _).1.2)]
  refine rk_unpacked F G e.f (fun j => F.off_σ (o j).2) (fun j => ?_) (fun j => ?_) fun j => G.off_σ (o' j).2
  · rw [v]; exact On.mono (On.image (On.mono (c.σ.on_Γ (lies_sheaf (a' j).2)) (Set.union_subset sub Set.sdiff_subset)) g) (z ▸ h₅)
  · rw [← F.sections_eq_factorSubspace (o j) (a j).1.2]; exact F.on_Γ h₆ (On.mono (a j).2 h₇)

theorem exists_tendsto {R : ℕ → Fin n ⊕ Fin n → Point k L} {U : Fin n ⊕ Fin n → Point k L'} (a : ∀ r j, c.Alg (R r j line))
    (o : ∀ r j, On (S \ c.σ.sites) (R r j line)) (i : ∀ r, OnDistinctSites (R r ∘ inl) ∧ OnDistinctSites (R r ∘ inr)) (h : ∀ j, SharpSeq (hyperfilter ℕ) (R · j))
    (t : ∀ j, Λ.To (R · j line) (U j line)) : ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ w' ≥ w₀,
      Tendsto (fun r => rk (unpacked e.f (fun j => c.σ.Γ w (sheaf (R r (inl j) e.E₁))) fun j => perm g (c.σ.Γ w' (sheaf (R r (inr j) e.E₂))))) (hyperfilter ℕ)
        (𝓝 ((w - 2 * ∑ j, ((U (inl j)).pairing (U (inl j))).re) * (w' - 2 * ∑ j, ((U (inr j)).pairing (U (inr j))).re) - 4 * ∑ j, ∑ l,
          ((U (inl j)).pairing (U (inl l)) * (U (inr l)).pairing (U (inr j)) + Ω Λ (U (inl j)) (U (inl l)) (U (inr j)) (U (inr l))).re)) := by
  obtain ⟨f, p, d⟩ := exists_copies (Fin n ⊕ Fin n) Set.countable_empty s (c.σ.countable.union (c.σ.countable.image g)) (by simp)
  have u (j) : SharpOver Λ (U j) := ⟨(h j).sharp_lim (t j), _, t j, (a · j)⟩
  have on (r j) : On (f j '' S) ((R r j).copy (f j) line) := by rw [hom_apply]; exact On.image (On.mono (o r j) Set.sdiff_subset) _
  have t' (j) : Λ.To (fun r => (R r j).copy (f j) line) ((U j).copy (f j) line) := by simpa using Λ.to_perm (f j) (t j)
  have on' (j) := Λ.on_of_to (t' j) (on · j)
  have q : Sharps Λ fun j => (U j).copy (f j) := ⟨fun j => (u j).copy _, fun a b n => On.indep (on' a) (on' b) (p.pairwise n)⟩
  rw [← elim_comp_inl_inr fun j => Point.copy ..] at q
  obtain ⟨w₀, v⟩ := q.exists_product e
  refine ⟨⌈w₀⌉₊ + 1, fun w l w' l' => ?_⟩
  obtain ⟨F, G, x, y, far, off, eq⟩ := exists_packed (n := n) e s sub dis (Set.countable_iUnion fun j => s.image (f j)) (w := w) (w' := w') (by omega) (by omega)
  have out (j) : f j '' S ⊆ (F.sites ∪ G.sites)ᶜ := fun _ m => off ⟨.inl (.inl (Set.mem_iUnion_of_mem j m)), (d j).subset_compl_left m⟩
  have v := v F G ⟨fun j => by rw [elim_comp_inl_inr]; exact On.mono (on' j) ((out j).trans (by simp)),
    fun j => by rw [elim_comp_inl_inr]; exact On.mono (on' j) ((out j).trans (by simp)), far⟩ (x ▸ Nat.ceil_le.1 (by omega)) (y ▸ Nat.ceil_le.1 (by omega))
  simp only [q.volume_twos_eq_pairing_formula, x, y, comp_apply, pairing_copy (u _).isBundleLine (u _).isBundleLine,
    ← Ω_congr ((u _).copy _) ((u _).copy _) ((u _).copy _) ((u _).copy _) ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩] at v
  have lim {ι : Type} [Finite ι] (E : M k → Submodule k (ι → k)) (A : Axis c) (l : (F.sites ∪ G.sites)ᶜ ⊆ A.sitesᶜ) (j) :=
    Flat.Optimal.to_Γ (Λ := Λ) A ⟨((h j).copy fun _ => f j).best (t' j) E, fun r => Point.mem (by simpa using a r j) E⟩
      fun r => Point.mem (On.mono (on r j) ((out j).trans l)) E
  have lim := (to_product e (fun j => lim e.E₁ F (by simp) (inl j)) fun j => lim e.E₂ G (by simp) (inr j)).tendsto_rk.const_mul (w * w' : ℝ)
  rw [v] at lim
  refine lim.congr fun r => ?_
  have sub' := Set.image_mono (f := g) sub
  have m (j) : On (g '' S \ g '' c.σ.sites) ((R r j).copy g line) := by rw [hom_apply, ← Set.image_sdiff g.injective]; exact On.image (o r j) g
  have b := rk_product_congr e F G (R := Sum.elim (R r ∘ inl) fun j => (R r (inr j)).copy g) (T := fun j => (R r j).copy (f j))
    (Sum.forall.2 ⟨fun j => On.mono (o r _) fun _ x => off ⟨.inl (.inr x.1), not_or_intro x.2 fun y => dis.notMem_of_mem_left x.1 (sub' y)⟩,
      fun j => On.mono (m _) fun _ x => off ⟨.inr x.1, not_or_intro (fun y => dis.notMem_of_mem_left (sub y) x.1) x.2⟩⟩)
    (fun j => On.mono (on r j) (out j)) (by
      have c (j l) := On.indep (o r j) (m l) (dis.mono Set.sdiff_subset Set.sdiff_subset)
      rintro (j | j) (l | l) n
      exacts [(i r).1 (by simpa using n), c .., (c ..).symm, (i r).2.copy g (by simpa using n)])
    (fun a b n => On.indep (on r a) (on r b) (p.pairwise n)) (Sum.forall.2 ⟨fun _ => ⟨_, rfl⟩, fun _ => .trans ⟨_, rfl⟩ (.symm ⟨_, rfl⟩)⟩)
  have mem (j) : (c.Alg ⊓ Bdl ⊓ On (S \ c.σ.sites)) (R r j line) := ⟨⟨a r j, (h j).isBundleLineSequence r⟩, o r j⟩
  rw [eq (fun _ => Point.mem (mem _) _) fun _ => Point.mem (mem _) _, b]
  simp only [hom_apply, elim_inl, elim_inr, comp_apply]

end GaussianFoundations.Points.Square
