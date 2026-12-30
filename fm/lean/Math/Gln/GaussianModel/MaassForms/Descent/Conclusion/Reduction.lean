import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.MaassForms.Descent.Hypotheses

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {Ω k₀ L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀] {G : HaarGroup} {P Q : Type} [MulAction G P] [Points G P]
  [MulAction G Q] [Points G Q] {C : Curve Ω G P} {v : C.Var} {ι : Type} [Finite ι]

theorem farAt_map (i : Q →[G] P) (h : Function.Injective i) (x : Q) : farAt G (i x) = farAt G x := by
  have : comap i (far G P) = far G Q := le_antisymm (fun s m => ⟨_, compl_image_mem_far i m, fun y n => by_contra fun o => n ⟨y, o, rfl⟩⟩)
    (tendsto_far_of_injective i h).le_comap
  simp [farAt, ← this, comap_comap, Function.comp_def]

theorem tendsto_farAt (x : P) : Tendsto (· • x) (farAt G x) (far G P) := tendsto_comap

instance farAt_neBot' (x : P) : (farAt G x).NeBot :=
  let ⟨g, t⟩ := exists_tendsto_far G x
  (tendsto_comap_iff.2 t : Tendsto g atTop (farAt G x)).neBot

section
variable [World L] [IsRich L] (s : v.Small L Q) {x : Q}

theorem small_field (X : L.Sub ι) : v.field (s.ext.emb X) := s.range_eq ▸ s.ext.emb.range_self X

theorem small_const {X : L.Sub ι} : s.var.const X ↔ v.const (s.ext.emb X) := by rw [s.const_eq]; rfl

theorem small_tr (g : G) (X : L.Sub ι) : v.tr g (s.ext.emb X) = s.ext.emb (s.var.tr g X) := by
  rw [v.tr_apply, s.var.tr_apply, ← s.val_eq, map_smul, s.pt_eq]

theorem small_frame {T} (m : T ∈ s.var.frames) : s.ext.frame T ∈ v.frames := s.frames_eq ▸ ⟨T, m, rfl⟩

theorem Equicontinuous.small {A : ℕ → L.Sub ι} (h : Equicontinuous v fun n => s.ext.emb (A n)) : Equicontinuous s.var A := fun ε p => by
  filter_upwards [h ε p] with α h n
  refine (h n).imp fun w h T m l o => ?_
  have := h _ (small_frame s m) (by rwa [s.ext.width_eq m.1]) (by simpa [s.ext.sites_eq m.1])
  rw [s.Γ_eq m o, Frame.jets, Frame.mark, ← s.pt_eq, s.ext.K_about m.1, s.ext.K_zero m.1, s.ext.unit_eq m.1] at this
  rw [Frame.jets, ← s.ext.emb.excess_hom_eq]
  simpa only [Frame.mark, Hom.map_sup, Hom.map_inf, Lax.map_pow] using this

theorem Separates.small {I : Type} {A : I → L.Sub Unit} (h : Separates v (s.ext.pt x) (.range fun i => s.ext.emb (A i))) :
    Separates s.var x (.range A) := by
  intro F _ p σ e t
  obtain ⟨i, k⟩ := s.ext.emb.exists_lift v.field.incl fun _ _ X => s.range_eq.symm ▸ v.field.incl_mem X
  let b : PartialFieldEmb v.field L := i.compPartialFieldEmb v.field.toLin
  have back {ι : Type} [Finite ι] {X : Ω.Sub ι} (m : v.field X) : s.ext.emb (b X) = X := (k _).trans (v.field.incl_toLin m)
  have inv {ι : Type} [Finite ι] (X : L.Sub ι) : b (s.ext.emb X) = X := s.ext.emb.eq_iff.1 (back (small_field s X))
  let q : PPoint v.field F := p.comp b.toPPoint fun _ _ _ _ => s.world.field _
  have eq {ι : Type} [Finite ι] (X : L.Sub ι) : q (s.ext.emb X) = p X := congrArg (p ·) (inv X)
  have := h F q (σ.comp (b.restrict v.const_le) fun _ _ X c => (small_const s).2 (by rwa [PartialFieldEmb.restrict_apply, back (v.const_le c)]))
    ⟨v.const_le, fun c => e.eq ((small_const s).2 (by rwa [← back (v.const_le c)] at c))⟩ (by
      rintro _ ⟨i, rfl⟩; simpa only [small_tr, ← map_smul, s.val_eq, eq, farAt_map _ s.ext.injective] using t _ ⟨i, rfl⟩)
  intro ι _ X _
  simpa only [s.val_eq, eq] using this ι _ (small_field s X)
end

structure Scene.Inside (S : Scene G) (v : C.Var) (x : P) extends S.C.Ext C where
  pt_eq : pt S.x = x
  range_eq : emb.range = v.field
  frames_eq : v.frames = frame '' S.v.frames
  ht_eq {ι : Type} [Finite ι] (X : S.Ω.Sub ι) : v.ht (emb X) = ht X
  val_eq {ι : Type} [Finite ι] (g : G) (X : S.Ω.Sub ι) : v.val (g • x) (emb X) = emb (S.v.val (g • S.x) X)
  tr_eq {ι : Type} [Finite ι] (g : G) (X : S.Ω.Sub ι) : v.tr g (emb X) = emb (S.v.tr g X)

theorem AreCoordinates.exists_scene {j : SitedFieldEmbedding k₀ Ω} {φ x} {I : Type} {A} {b : I → _} (h : AreCoordinates v j φ x A b) :
    ∃ (S : Scene G) (s : S.Inside v x) (j₀ : SitedFieldEmbedding k₀ S.Ω) (A₀ : I → ℤ → _), AreCoordinates S.v j₀ φ S.x A₀ b ∧ j = s.emb.comp j₀ ∧
      A = fun i n => s.emb (A₀ i n) := by
  obtain ⟨L, _, _, Q, _, _, ⟨s⟩⟩ := v.exists_small
  obtain ⟨x, r, rfl⟩ : x ∈ s.ext.pt '' {y | s.var.Rational y} := s.rational ▸ h.rational
  obtain ⟨j₀, e⟩ := s.ext.emb.exists_lift j fun _ _ X => s.range_eq.symm ▸ v.const_le (h.const X)
  obtain rfl : j = s.ext.emb.comp j₀ := SitedFieldEmbedding.ext fun _ _ X => (e X).symm
  have ex (i : I) (n : ℤ) : ∃ X, s.ext.emb X = A i n := s.ext.emb.range_apply.1 (s.range_eq.symm ▸ ((h.coordinate i).reads n).field)
  choose A₀ a using ex
  obtain rfl : A = fun i n => s.ext.emb (A₀ i n) := by simp [a]
  have val {ι : Type} [Finite ι] (g : G) (X : L.Sub ι) : v.val (g • s.ext.pt x) (s.ext.emb X) = s.ext.emb (s.var.val (g • x) X) := by
    rw [← map_smul, s.val_eq]
  refine ⟨⟨s.var, s.world, x, r⟩, ⟨s.ext, rfl, s.range_eq, s.frames_eq, s.ht_eq, val, small_tr s⟩, j₀, A₀,
    ⟨r, fun X => (small_const s).2 (h.const X), fun i => ?_, h.separates.small s⟩, rfl, rfl⟩
  have c := h.coordinate i
  refine ⟨fun n => ⟨s.world.field _, ?_⟩, fun n => s.world.bdl_iff.1 (s.bdl_iff.1 (c.bdl n)), ?_, c.equicontinuous.small s⟩
  · simpa only [val, SitedFieldEmbedding.comp_apply, Emb.dist_eq, farAt_map _ s.ext.injective] using (c.reads n).tendsto
  · simpa only [s.ht_eq, s.world.ht_eq] using c.ht_le

end Maass.Descent
