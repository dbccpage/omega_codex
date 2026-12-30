import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.ErrorCorrection
import Gln.GaussianModel.SteinbergForms.Frames.RationalField
import Gln.GaussianModel.SteinbergForms.Variety.Uniqueness
import Gln.GaussianModel.SteinbergForms.Variety.Stars.Multiplicities
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Ultraproduct
import Gln.GaussianModel.SteinbergForms.Model.Restriction.Variety
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Lin.Map Maass Filter Topology Variety Variety.Var Correction
open SteinbergRankThree.Surface.Var (steps)

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P P' I : Type} [MulAction G P] [MulAction G P'] {V : Set G} {t t' w u : Width} {a n : ℕ}
  {d : Layout a} {k N : SubField Ω} {k' : SubField Ω'} {F : Set (Frame Ω G P)} {F' : Set (Frame Ω' G P')} {pts : Set P}
  {E : I → Lin} [∀ i, Tensor (E i)] {Z : I → Type} [∀ i, MulAction G (Z i)] {𝒰 : Ultrafilter I}

theorem Cell.Within.scale {β : Cell G} {s : Width} (h : β.Within V t) (p : s.Pos) : (s • β).Within V (s * t) :=
  ⟨(supp_scale_subset ..).trans h.1, peak_scale p β ▸ mul_le_mul_of_nonneg_left h.2 p.le⟩

namespace Correction

theorem Sizes.leaf {C b} (h : Sizes C b t t' w u) (l : b ≤ C) : b • t ≤ u := (smul_le_smul_of_nonneg_right l h.pos.le).trans h.thin

theorem Sizes.step_pos {C b} (h : Sizes C b t t' w u) (l : 0 < C) : u.Pos := (h.pos.smul l).mono h.thin

theorem Sizes.step_le {C b} (h : Sizes C b t t' w u) (l : 1 ≤ C) : u ≤ w := (le_smul_of_one_le_left (h.step_pos (by linarith)).le l).trans h.wide

omit [Tensor Ω] in
theorem graph_sub (f g : Ω.Map Unit Unit) :
    (f - g).graph = (relOfMat (.fst - .snd)).relComp ((f.graph.relProd g.graph).relComp (relOfMat (.pair 1 1))) := by
  rw [← graph_ofMat, ← graph_ofMat, ← Lin.Map.graph_prod, ← graph_comp, ← graph_comp]; congr 1; ext1; simp

structure Takes (σ : PartialFieldEmb N Ω') (fr : Frame Ω G P → Frame Ω' G P') (p : P → P') (k : SubField Ω) (k' : SubField Ω') (F : Set (Frame Ω G P))
    (F' : Set (Frame Ω' G P')) (pts : Set P) : Prop where
  le : k ≤ N
  const {X : Ω.Sub (Unit ⊕ Unit)} : k X → k' (σ X)
  mem {T} : T ∈ F → fr T ∈ F'
  width {T} : T ∈ F → (fr T).width = T.width
  sites {T} : T ∈ F → (fr T).sites = T.sites
  K {T x} : T ∈ F → x ∈ pts → ∀ ψ, N (T.K x ψ) ∧ σ (T.K x ψ) = (fr T).K (p x) ψ

namespace Carrier

theorem map {σ : PartialFieldEmb N Ω'} {fr p} (C : Carrier k F pts d n V t t' w u) (h : Takes σ fr p k k' F F' pts) :
    ∃ C' : Carrier k' F' (p '' pts) d n V t t' w u, ∀ e i, rk (C'.T e i).space = rk (C.T e i).space := by
  let R (X : Ω.Sub Unit) (Y) := N X ∧ σ X = Y
  let M (f : Ω.Map Unit Unit) (g) := N.HasMap f ∧ σ.onMap f = g
  have inf {X Y X' Y'} (a : R X Y) (b : R X' Y') : R (X ⊓ X') (Y ⊓ Y') := ⟨N.inf a.1 b.1, by rw [σ.map_inf a.1 b.1, a.2, b.2]⟩
  have sup {X Y X' Y'} (a : R X Y) (b : R X' Y') : R (X ⊔ X') (Y ⊔ Y') := ⟨Class.sup _ a.1 b.1, by rw [σ.map_sup a.1 b.1, a.2, b.2]⟩
  have im {f g X Y} (a : M f g) (b : R X Y) : R (f.image X) (g.image Y) := ⟨a.1.image b.1, by rw [← a.2, ← b.2]; exact PHom.map_image _ a.1 b.1⟩
  have le {X Y X' Y'} (a : R X Y) (b : R X' Y') (l : X ≤ X') : Y ≤ Y' := a.2 ▸ b.2 ▸ σ.mono a.1 b.1 l
  have mul {f g f' g'} (a : M f g) (b : M f' g') : M (f * f') (g * g') := ⟨a.1.comp b.1, by rw [← a.2, ← b.2]; exact PHom.onMap_comp _ a.1 b.1⟩
  have sub {f g f' g'} (a : M f g) (b : M f' g') : M (f - f') (g - g') := ⟨a.1.sub b.1, by rw [← a.2, ← b.2]; exact PHom.onMap_sub _ a.1 b.1⟩
  have eq {f g f' g'} (a : M f g) (b : M f' g') (e : f = f') : g = g' := by rw [← a.2, ← b.2, e]
  have mv {f f'} (g) (a : M f f') : M ((perm g).onMap f) ((perm g).onMap f') :=
    have m : N.HasMap ((perm g).onMap f) := by simpa only [Hom.map_graph, Class.HasMap] using N.perm_mem g a.1
    ⟨m, graph_injective (by rw [PHom.graph_onMap _ m, ← Hom.map_graph, ← Hom.map_graph, ← a.2, PHom.graph_onMap _ a.1]; exact σ.map_perm g a.1)⟩
  have ξ {b i} : M (C.ξ b i) (σ.onMap (C.ξ b i)) := ⟨h.le (C.const_scalar b i), rfl⟩
  have Λ {b i} : M (C.Λ b i) (σ.onMap (C.Λ b i)) := ⟨h.le (C.const_form b i), rfl⟩
  have st (i j) : M (steps (C.ξ none) i j) (steps (fun i => σ.onMap (C.ξ none i)) i j) := j.rec ⟨.one, PHom.onMap_one _⟩ fun _ => mul ξ
  have K {e i x ψ} (m : x ∈ pts) : R ((C.T e i).K x ψ) ((fr (C.T e i)).K (p x) ψ) := h.K (C.mem e i) m ψ
  have T {e i} : R (C.T e i).space (fr (C.T e i)).space := by simpa only [Frame.K_zero] using K (e := e) (i := i) (ψ := 0) C.pt_mem
  have unit (e i) : (fr (C.T e i)).unit = (C.T e i).unit := by
    simpa [T.2, Frame.rk_space, h.width (C.mem e i), (G.vol_pos (C.T e i).width_pos).ne'] using σ.rk_eq (T (e := e) (i := i)).1
  exact ⟨{
    T e i := fr (C.T e i), pt := p C.pt, ξ b i := σ.onMap (C.ξ b i), Λ b i := σ.onMap (C.Λ b i), pt_mem := ⟨_, C.pt_mem, rfl⟩, mem _ _ := h.mem (C.mem ..)
    width_eq _ _ := (h.width (C.mem ..)).trans (C.width_eq ..)
    unit_eq e i := by rw [unit, unit, C.unit_eq]
    sites _ _ := (h.sites (C.mem ..)).trans_subset (C.sites ..)
    const_scalar _ _ := by rw [PHom.graph_onMap _ ξ.1]; exact h.const (C.const_scalar ..)
    const_form _ _ := by rw [PHom.graph_onMap _ Λ.1]; exact h.const (C.const_form ..)
    on_scalar _ _ := by rw [PHom.graph_onMap _ ξ.1]; exact σ.toPPoint.on ξ.1 (C.on_scalar ..)
    on_form _ _ := by rw [PHom.graph_onMap _ Λ.1]; exact σ.toPPoint.on Λ.1 (C.on_form ..)
    scalar_K := by rintro _ b _ ⟨x, m, rfl⟩ l β; exact le (im ξ (K m)) (K m) (C.scalar_K b m l β)
    form_K := by rintro _ b _ ⟨x, m, rfl⟩ l β α; exact le (im Λ (inf (K m) (K m))) (inf (K m) (K m)) (C.form_K b m l β α)
    comm_scalar b c _ l := eq (mul ξ ξ) (mul ξ ξ) (C.comm_scalar b c l)
    comm_form b c _ l := eq (mul Λ ξ) (mul ξ Λ) (C.comm_form b c l)
    comm_copy l r s := eq (mul (mv _ Λ) Λ) (mul Λ (mv _ Λ)) (C.comm_copy l r s)
    spans l := le T ⟨Class.finsetSup _ fun _ _ => (im ξ T).1, (PHom.map_finsetSup _ fun _ _ => (im ξ T).1).trans (Finset.sup_congr rfl fun _ _ => (im ξ T).2)⟩ (C.spans l)
    divides := by
      rintro _ b _ _ _ ⟨x, m, rfl⟩ l r s; exact le (im (sub (mul Λ ξ) (mul (st ..) Λ)) (inf T T)) (sup (K m) (K m)) (C.divides b m l r s)
    scalar_onto l s := le T (sup (im ξ T) (K C.pt_mem)) (C.scalar_onto l s)
    form_onto l r s := le (inf T T) (sup (im Λ (inf T T)) (sup (K C.pt_mem) (K C.pt_mem))) (C.form_onto l r s) }, fun _ _ => T.2 ▸ σ.rk_eq T.1⟩

theorem limit {F : ∀ i, Set (Frame (E i) G (Z i))} {k : ∀ i, SubField (E i)} {k' : SubField (FieldUltraproduct 𝒰 E)} {pts s F'} {r : ℝ} (p : ∀ i, Width.Pos (s i)) (r0 : 0 < r)
    (C : ∀ j, Carrier (k j) (F j) (pts j) d n V (s j * t) (s j * t') (s j * w) (s j * u)) (big : ∀ j e i, r ≤ rk ((C j).T e i).space)
    (mem : ∀ T U, (∀ j, T j ∈ F j) → Frame.IsLim (𝒰 := 𝒰) s T U → U ∈ F')
    (const : ∀ (X : ∀ j, (E j).Sub (Unit ⊕ Unit)) [HasLim X], (∀ j, k j (X j)) → k' (ulim 𝒰 X)) : Nonempty (Carrier k' F' (Set.univ.pi pts) d n V t t' w u) := by
  have wd (e i j) : ((C j).T e i).width = s j * (![w, u] e + (i ⊓ n : ℕ) * u) := by rw [(C j).width_eq]; fin_cases e <;> dsimp <;> ring
  have ⟨j⟩ := nonempty_of_neBot (𝒰 : Filter I)
  choose U lim width sites using fun e i => Frame.exists_isLim 𝒰 (T := fun j => (C j).T e i)
    (fun l => (mul_pos_iff_of_pos_left (p j l)).1 ((wd e i j ▸ Frame.width_pos _) l)) (wd e i) (d.countable e) (fun j => (C j).sites e i) r0 (.of_forall (big · e i))
  let R (X : ∀ j, (E j).Sub Unit) (Y) := ∃ _ : HasLim X, ulim 𝒰 X = Y
  let M (f : ∀ j, (E j).Map Unit Unit) (g : (FieldUltraproduct 𝒰 E).Map Unit Unit) := ∃ _ : HasLim fun j => (f j).graph, (ulim 𝒰 fun j => (f j).graph) = g.graph
  have inf {X Y X' Y'} : R X Y → R X' Y' → R (fun j => X j ⊓ X' j) (Y ⊓ Y') := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨inferInstance, by rw [ultralimit_inf, a, b]⟩
  have sup {X Y X' Y'} : R X Y → R X' Y' → R (fun j => X j ⊔ X' j) (Y ⊔ Y') := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨inferInstance, by rw [ultralimit_sup, a, b]⟩
  have im {f g X Y} : M f g → R X Y → R (fun j => (f j).image (X j)) (g.image Y) := fun ⟨_, a⟩ ⟨_, b⟩ =>
    ⟨inferInstance, (ultralimit_relImage (fun j => (f j).graph) X).trans (by rw [a, b]; rfl)⟩
  have le {X Y X' Y'} : R X Y → R X' Y' → (∀ j, X j ≤ X' j) → Y ≤ Y' := fun ⟨_, a⟩ ⟨_, b⟩ l => a ▸ b ▸ ultralimit_mono₄ (.of_forall l)
  have mul {f g f' g'} : M f g → M f' g' → M (fun j => f j * f' j) (g * g') := fun ⟨_, a⟩ ⟨_, b⟩ => by
    simp only [M, mul_eq_comp, graph_comp]; exact ⟨inferInstance, by rw [ultralimit_relComp, a, b]⟩
  have sub {f g f' g'} : M f g → M f' g' → M (fun j => f j - f' j) (g - g') := fun ⟨_, a⟩ ⟨_, b⟩ => by
    simp only [M, Correction.graph_sub]; exact ⟨inferInstance, by rw [ultralimit_relComp, ultralimit_relComp, ultralimit_relProd, ultralimit_relOfMat, ultralimit_relOfMat, a, b]⟩
  have eq {f g f' g'} : M f g → M f' g' → (∀ j, f j = f' j) → g = g' := fun ⟨_, a⟩ ⟨_, b⟩ e => graph_injective (by simp only [← a, ← b, e])
  have mv {f f'} (g) : M f f' → M (fun j => (perm g).onMap (f j)) ((perm g).onMap f') := fun ⟨_, a⟩ => by
    simp only [M, ← Hom.map_graph]; exact ⟨HasLim.perm g, a ▸ ultralimit_perm _ g⟩
  have ex {S : Set Site} {f : ∀ j, (E j).Map Unit Unit} (c : S.Countable) (o : ∀ j, On S (f j).graph) : ∃ g, M f g ∧ On S g.graph :=
    have h := HasLim.of_on c o; ⟨ultralimitMap 𝒰 f, ⟨h, ultralimit_graph f⟩, ultralimit_graph f ▸ on_ultralimit (.of_forall o)⟩
  choose x ξ ox using fun b i => ex (d.countable 0) fun j => (C j).on_scalar b i
  choose y Λ oy using fun b i => ex ((d.countable 0).union (d.countable 1)) fun j => (C j).on_form b i
  have st (i l) : M (fun j => steps ((C j).ξ none) i l) (steps (x none) i l) := by
    induction l with
    | zero => simp only [M, steps, ← ofMat_one, graph_ofMat]; exact ⟨inferInstance, ultralimit_relOfMat _⟩
    | succ l h => exact mul (ξ ..) h
  have K (e i x ψ) : R (fun j => ((C j).T e i).K (x j) (s j • ψ)) ((U e i).K x ψ) := ⟨(lim e i).hasLim_K .., ((lim e i).K ..).symm⟩
  have T (e i) : R (fun j => ((C j).T e i).space) (U e i).space := ⟨(lim e i).hasLim_space, (lim e i).space.symm⟩
  exact ⟨{
    T := U, pt j := (C j).pt, ξ := x, Λ := y, pt_mem := fun j _ => (C j).pt_mem, mem e i := mem _ _ (fun j => (C j).mem e i) (lim e i), width_eq := width
    unit_eq e i := tendsto_nhds_unique (lim e i).tendsto_unit ((lim e 0).tendsto_unit.congr fun j => by rw [(C j).unit_eq e i])
    sites e i := (sites e i).le, on_scalar := ox, on_form := oy
    const_scalar b i := have ⟨_, e⟩ := ξ b i; e ▸ const _ fun j => (C j).const_scalar b i
    const_form b i := have ⟨_, e⟩ := Λ b i; e ▸ const _ fun j => (C j).const_form b i
    scalar_K b _ m l β := le (im (ξ ..) (K ..)) (K ..) fun j => (C j).scalar_K b (m j trivial) l _
    form_K b _ m l β α := le (im (Λ ..) (inf (K ..) (K ..))) (inf (K ..) (K ..)) fun j => (C j).form_K b (m j trivial) l ..
    comm_scalar b c _ l := eq (mul (ξ ..) (ξ ..)) (mul (ξ ..) (ξ ..)) fun j => (C j).comm_scalar b c l
    comm_form b c _ l := eq (mul (Λ ..) (ξ ..)) (mul (ξ ..) (Λ ..)) fun j => (C j).comm_form b c l
    comm_copy l r s := eq (mul (mv _ (Λ ..)) (Λ ..)) (mul (Λ ..) (mv _ (Λ ..))) fun j => (C j).comm_copy l r s
    spans {i} l := by
      choose _ e using fun b : d.ι => im (ξ b i) (T 0 i)
      exact le (T ..) ⟨HasLim.finsetSup _, by rw [ultralimit_finsetSup]; simp only [e]⟩ fun j => (C j).spans l
    divides b _ _ _ m l r s := le (im (sub (mul (Λ ..) (ξ ..)) (mul (st ..) (Λ ..))) (inf (T ..) (T ..))) (sup (K ..) (K ..)) fun j =>
      (C j).divides b (m j trivial) l (r.scale (p j)) (s.scale (p j))
    scalar_onto l s := le (T ..) (sup (im (ξ ..) (T ..)) (K ..)) fun j => (C j).scalar_onto l (s.scale (p j))
    form_onto l r s := le (inf (T ..) (T ..)) (sup (im (Λ ..) (inf (T ..) (T ..))) (sup (K ..) (K ..))) fun j => (C j).form_onto l (r.scale (p j)) (s.scale (p j)) }⟩

end Carrier

theorem le_sup_of_excess_le_of_excess_eq {Y N B B' : Ω.Sub Unit} (l : Y ≤ N) (h : N ≤ Y ⊔ B) (g : exc Y B ≤ exc Y B') (e : exc N B = exc N B') : N ≤ Y ⊔ B' :=
  excess_eq_zero₂.1 (le_antisymm (by linarith [SteinbergRankThree.Correction.excess_sup_eq_sub_of_le l B', SteinbergRankThree.Correction.excess_le_of_le_sup₂ h]) (exc_nonneg ..))

end Correction

variable [Complete Ω] [Complete Ω'] {S : Variety Ω G P} {S' : Variety Ω' G P'}

namespace Variety

theorem Ext.takes (e : S.Ext S') (c : e.emb.range ≤ k') (l : F ⊆ S.frames) (m : ∀ T ∈ F, e.frame T ∈ F') :
    Takes (e.emb.compPartialFieldEmb (.refl ⊤)) e.frame e.pt k k' F F' pts :=
  ⟨le_top, fun _ => c ⟨_, trivial, rfl⟩, m _, fun m => e.width_eq (l m), fun m => e.sites_eq (l m), fun m _ _ => ⟨trivial, (e.K_eq (l m) ..).symm⟩⟩

theorem HasCarriers.limit {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, Complete (E i)] {S : ∀ i, Variety (K i) G P}
    {X : ∀ i, Variety (E i) G (Z i)} {S' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)} {s : I → Width} (h : HasCarriers (fun i => (S i).frames) S'.bound S'.nhd)
    {k : ∀ i, SubField (E i)} {k' : SubField (FieldUltraproduct 𝒰 E)} {F : ∀ i, Set _} {F'} (e : ∀ i, (S i).Ext (X i)) (big : ∀ i, 1 ≤ s i)
    (le : ∀ i, (e i).emb.range ≤ k i) (mem : ∀ i, ∀ T ∈ (S i).frames, (e i).frame T ∈ F i)
    (const : ∀ (X : ∀ i, (E i).Sub (Unit ⊕ Unit)) [HasLim X], (∀ i, k i (X i)) → k' (ulim 𝒰 X))
    (all : ∀ T U, (∀ i, T i ∈ F i) → Frame.IsLim (𝒰 := 𝒰) s T U → U ∈ F') : S'.CarriesOn k' F' (Set.univ.pi fun i => .range (e i).pt) := by
  obtain ⟨C, l, V, v, small, h⟩ := h
  refine ⟨C, l, V, v, small, fun z a => ?_⟩
  obtain ⟨d, r, p, h⟩ := h z a
  choose c large using fun i => h i _ (big i)
  choose c' same using fun i => (c i).map ((e i).takes (le i) le_rfl (mem i))
  simp only [← Set.image_univ]
  exact ⟨d, Carrier.limit (fun i => Width.pos_one.mono (big i)) p c' (fun j e i => (large j e i).trans (same j e i).ge) all const⟩

theorem CarriesOn.map {σ : PartialFieldEmb N Ω'} {fr p} (h : S.CarriesOn k F pts) (m : Takes σ fr p k k' F F' pts) (bound : S'.bound = S.bound) (nhd : S'.nhd = S.nhd) :
    S'.CarriesOn k' F' (p '' pts) :=
  have ⟨C, l, V, v, small, h⟩ := h; ⟨C, bound ▸ l, V, v, nhd ▸ small, fun z a => (h (bound ▸ z) a).imp fun _ ⟨c⟩ => (c.map m).nonempty⟩

variable [IsRich Ω] {v : S.Var}

theorem CarriesOn.generic (h : S.CarriesOn v.const v.frames pts) (dense : ∃ᶠ x in S.generic, x ∈ pts) : S.CarriesOn v.const v.frames {v.pt} := by
  obtain ⟨c, big, V, nhd, small, h⟩ := h
  refine ⟨c, big, V, nhd, small, fun {t t' w u a n} z l => (h z l).imp fun d ⟨C⟩ => ?_⟩
  have le {A B : Ω.Sub Unit} {Y Z} (a : v.Values A Y) (b : v.Values B Z) (h : ∀ x ∈ pts, Y x ≤ Z x) : A ≤ B :=
    excess_eq_zero₂.1 (tendsto_nhds_unique_of_frequently_eq (v.tendsto_excess₂ a b) tendsto_const_nhds (dense.mono fun x m => excess_eq_zero₂.2 (h x m)))
  have K {e i ψ} := v.values_K (C.mem e i) ψ
  have T (e i) := v.const_space (C.mem e i)
  have root {β : Cell G} (s : β.Within V t) := C.fits (e := 0) v.subset ⟨s.1.trans small, s.2⟩ ((z.leaf big).trans (z.step_le (S.one_le_bound.trans big)))
  have leaf {β : Cell G} (s : β.Within V t) := C.fits (e := 1) v.subset ⟨s.1.trans small, s.2⟩ (z.leaf big)
  refine ⟨{ C with pt := v.pt, pt_mem := rfl, scalar_K := ?_, form_K := ?_, divides := ?_, scalar_onto := ?_, form_onto := ?_ }⟩
  · rintro _ b i rfl l β
    exact le (v.values_relImage (C.const_scalar b i) K) K fun x m => C.scalar_K b m l β
  · rintro _ b i rfl l β α
    exact le (v.values_relImage (C.const_form b i) (Tracks.inf K K)) (Tracks.inf K K) fun x m => C.form_K b m l β α
  · rintro _ b i β α rfl l r s
    have st (j : ℕ) : v.const.HasMap (steps (C.ξ none) (i + 1) j) := j.rec .one fun _ => .comp (C.const_scalar ..)
    exact le (v.values_const (Class.HasMap.image (.sub (.comp (C.const_form ..) (C.const_scalar ..)) (.comp (st a) (C.const_form ..))) (v.const.inf (T ..) (T ..))))
      (Tracks.sup K K) fun x m => C.divides b m l r s
  · intro i β l s
    have f := C.fits (e := 0) v.subset ⟨s.1.trans small, s.2⟩ z.thick (i + 1)
    refine le_sup_of_excess_le_of_excess_eq (C.scalar_space none l) (C.scalar_onto l s) ?_ ((S.exc_K f _).trans (S.exc_K f _).symm)
    simpa [SteinbergForms.Stars.kernels] using v.excess_kernels_le_generic (ι := Unit) (fun _ => C.mem ..) (fun _ => f) Subsingleton.pairwise
      (Class.HasMap.image (C.const_scalar none i) (T 0 i)) C.pt
  intro i β α l r s
  have d := C.apart (i + 1) (a + 1)
  refine le_sup_of_excess_le_of_excess_eq (C.form_space none l) (C.form_onto l r s) ?_ ?_
  · simpa [SteinbergForms.Stars.kernels, Finset.univ_fin2] using v.excess_kernels_le_generic (L := ![C.T 0 (i + 1), C.T 1 (a + 1)]) (α := ![β, α])
      (Fin.forall_fin_two.2 ⟨C.mem .., C.mem ..⟩) (Fin.forall_fin_two.2 ⟨root r _, leaf s _⟩) (by simp [Pairwise, d, d.symm])
      (Class.HasMap.image (C.const_form none i) (v.const.inf (T 0 i) (T 1 0))) C.pt
  · simp only [excess_inf_sup_of_on_compl₂ (Frame.on_space _) (Frame.on_K ..) (On.compl (Frame.on_space _) d) (On.compl (Frame.on_K ..) d), S.exc_K (root r _), S.exc_K (leaf s _)]

theorem CarriesOn.carries [S.UniqueFrames] [v.Pointed] (h : S.CarriesOn v.const v.frames {v.pt}) : v.Carries := by
  refine ⟨h, fun {T T' α} m m' f z w ε p => ?_⟩
  have pos {U} (f : S.Fits U α) : 0 < exc U.space (U.K v.pt α) := S.exc_K f _ ▸ mul_pos U.unit_pos (Cell.area_pos.2 z)
  have := pos f; have := T.rk_pos
  exact (into_of_nearIso (ε := ε / 2) v.rich (UniqueFrames.nearIso (Ext.refl S).source_like v T m T' m' w (fun _ : Unit => α) (fun _ => f)
    (ε / 2 * exc T.space (T.K v.pt α) / rk T.space) (by positivity)) () (by simp) (by simp) (pos (f.of_width_le (v.subset m') w.le))
      (div_mul_cancel₀ _ this.ne').le).mono (by linarith)

theorem CarriesOn.carries_of_ext [S.UniqueFrames] [v.Pointed] {pts} (h : S'.CarriesOn ⊤ S'.frames pts) (e : S'.Ext S) (c : e.emb.range ≤ v.const)
    (m : ∀ T ∈ S'.frames, e.frame T ∈ v.frames) (dense : ∃ᶠ x in S.generic, x ∈ e.pt '' pts) : v.Carries :=
  ((h.map (e.takes c le_rfl m) e.bound_eq e.nhd_eq).generic dense).carries

omit [IsRich Ω] in
theorem Var.Carries.enlarges {v' : S'.Var} (h : v.Carries) (e : v.Enlarges v') : v'.Carries := by
  have c {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : v.const X) : v'.const (e.emb X) := e.emb_const x ▸ e.hom.const x
  have wd {T} (m : T ∈ v.frames) : (e.hom.frame T).width = T.width := by simpa using e.hom.width_eq m
  constructor
  · simpa using h.carriers.map (σ := e.emb) (p := fun _ => v'.pt)
      ⟨v.const_le, c, e.hom.mem, wd, e.hom.sites_eq, by rintro T _ m rfl ψ; exact ⟨v.field_K m ψ, e.emb_K m ψ⟩⟩ e.bound_eq e.nhd_eq
  rw [e.frames_eq]
  rintro _ _ α ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ f z w ε p
  rw [wd m, wd m'] at w
  replace f : S.Fits T α := ⟨v.subset m, e.nhd_eq ▸ f.small, by simpa only [e.bound_eq, wd m] using f.wide⟩
  have pad {T} (m : T ∈ v.frames) : (v.pad T α).map e.emb.toPPoint = v'.pad (e.hom.frame T) α :=
    (Sys.map_sys _ (v.const_le (v.const_space m)) (v.field_K m α)).trans
      (congrArg₂ sys ((e.emb_const (v.const_space m)).trans (e.hom.map_space m)) (e.emb_K m α))
  simpa only [pad m, pad m'] using (h.copies m m' f z w ε p).map e.emb v.const_le c (v.over_pad m f z) (v.over_pad m' (f.of_width_le (v.subset m') w.le) z)

end Variety

theorem OpenHom.carries {H : DimGroup} (f : OpenHom H G) (n : S.nhd ⊆ f.range) {v : S.Var} (h : v.Carries) : (f.var n v).Carries := by
  obtain ⟨c, big, V, nhd, small, car⟩ := h.carriers
  have push {β : Cell H} {t} (h : β.Within (f ⁻¹' V) t) : (f.push β).Within V t := by simpa [Cell.Within] using h
  refine ⟨⟨c, big, f ⁻¹' V, f.isOpenEmbedding.continuous.tendsto' 1 1 (map_one _) nhd, Set.preimage_mono small, fun z l => (car z l).imp fun d ⟨C⟩ => ?_⟩, ?_⟩
  swap
  · exact ⟨{ C with
      T e i := f.frame (C.T e i), pt := f.pt.symm C.pt, mem e i := ⟨_, C.mem e i, rfl⟩, scalar_K b _ m l _ := C.scalar_K b m l _, form_K b _ m l _ _ := C.form_K b m l _ _
      divides b _ _ _ m l r s := C.divides b m l (push r) (push s), scalar_onto l s := C.scalar_onto l (push s), form_onto l r s := C.form_onto l (push r) (push s) }⟩
  rintro _ _ α ⟨T, m, rfl⟩ ⟨T', m', rfl⟩ a z
  exact h.copies (α := f.push α) m m' ⟨v.subset m, by simpa using a.small, by simpa using a.wide⟩ (by simpa only [← Cell.peak_pos, peak_push] using z)

end SteinbergForms
