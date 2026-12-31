import Gln.GaussianModel.SteinbergForms.Cycles.Koszul
import Gln.GaussianModel.SteinbergForms.Variety.Extension.ChangeOfConstants
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Cycle
variable {G : DimGroup} {I ι κ n n' : Type} [Fintype ι] [Fintype κ] [Finite n] [Finite n'] {E : I → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)]
  {Z : I → Type} [∀ i, MulAction G (Z i)] {𝒰 : Ultrafilter I} {V : ∀ i, Variety (E i) G (Z i)} {V' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)}
  {K : ∀ i, (V i).Ground} {K' : V'.Ground} {U : Set Site} {v : ℝ}
set_option linter.unusedSectionVars false

structure Cycle.Lim (X : ∀ i, (E i).Sub n) (X' : (FieldUltraproduct 𝒰 E).Sub n) : Prop where
  hasLim : HasLim X
  eq : ulim 𝒰 X = X'

namespace Cycle.Lim
variable {X Y : ∀ i, (E i).Sub n} {X' Y' : (FieldUltraproduct 𝒰 E).Sub n} {A : ∀ i, (E i).Sub n'} {A' : (FieldUltraproduct 𝒰 E).Sub n'} {f : ∀ i, (E i).Map n n'}
  {f' : (FieldUltraproduct 𝒰 E).Map n n'}

theorem top : Lim (fun i => (⊤ : (E i).Sub n)) (⊤ : (FieldUltraproduct 𝒰 E).Sub n) := ⟨inferInstance, by simp⟩
theorem bot : Lim (fun i => (⊥ : (E i).Sub n)) (⊥ : (FieldUltraproduct 𝒰 E).Sub n) := ⟨inferInstance, by simp⟩
theorem inf : Lim X X' → Lim Y Y' → Lim (fun i => X i ⊓ Y i) (X' ⊓ Y') | ⟨_, a⟩, ⟨_, b⟩ => ⟨inferInstance, by simp [a, b]⟩
theorem sup : Lim X X' → Lim Y Y' → Lim (fun i => X i ⊔ Y i) (X' ⊔ Y') | ⟨_, a⟩, ⟨_, b⟩ => ⟨inferInstance, by simp [a, b]⟩
theorem prod : Lim X X' → Lim A A' → Lim (fun i => (X i).prod (A i)) (X'.prod A') | ⟨_, a⟩, ⟨_, b⟩ => ⟨inferInstance, by simp [a, b]⟩
theorem pow {Q : ∀ i, (E i).Sub Unit} {Q' : (FieldUltraproduct 𝒰 E).Sub Unit} : Lim Q Q' → Lim (fun i => (Q i).pow n) (Q'.pow n) | ⟨_, a⟩ => ⟨inferInstance, by simp [a]⟩
theorem image : Lim (fun i => (f i).graph) f'.graph → Lim X X' → Lim (fun i => (f i).image (X i)) (f'.image X')
  | ⟨_, a⟩, ⟨_, b⟩ => by unfold Lin.Map.image; exact ⟨inferInstance, by rw [ultralimit_relImage, a, b]⟩
theorem preimage : Lim (fun i => (f i).graph) f'.graph → Lim A A' → Lim (fun i => (f i).preimage (A i)) (f'.preimage A')
  | ⟨_, a⟩, ⟨_, b⟩ => by unfold Lin.Map.preimage; exact ⟨inferInstance, by rw [ultralimit_relPreimage, a, b]⟩

theorem finsetInf {X : ∀ i, ι → (E i).Sub n} {X' : ι → (FieldUltraproduct 𝒰 E).Sub n} (h : ∀ a, Lim (X · a) (X' a)) (s : Finset ι) : Lim (fun i => s.inf (X i)) (s.inf X') :=
  have := fun a => (h a).1; ⟨inferInstance, by simp [(h _).2]⟩
theorem finsetSup {X : ∀ i, ι → (E i).Sub n} {X' : ι → (FieldUltraproduct 𝒰 E).Sub n} (h : ∀ a, Lim (X · a) (X' a)) (s : Finset ι) : Lim (fun i => s.sup (X i)) (s.sup X') :=
  have := fun a => (h a).1; ⟨inferInstance, by simp [(h _).2]⟩

theorem exc : Lim X X' → Lim Y Y' → Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 (exc X' Y')) | ⟨_, a⟩, ⟨_, b⟩ => a ▸ b ▸ tendsto_exc_ultralimit 𝒰 X Y
theorem dist (x : Lim X X') (y : Lim Y Y') : Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 (dist X' Y')) := by simpa only [dist_eq_excess_add_excess] using (x.exc y).add (y.exc x)
theorem le : Lim X X' → Lim Y Y' → (∀ i, X i ≤ Y i) → X' ≤ Y' | ⟨_, a⟩, ⟨_, b⟩, h => a ▸ b ▸ ultralimit_mono₄ (.of_forall h)
theorem congr : Lim X X' → Lim Y Y' → (∀ᶠ i in 𝒰, X i = Y i) → X' = Y' | ⟨_, a⟩, ⟨_, b⟩, h => a ▸ b ▸ ultralimit_congr₄ h
theorem on : Lim X X' → (∀ i, On U (X i)) → On U X' | ⟨_, a⟩, h => a ▸ on_ultralimit (.of_forall h)
theorem const (k : Variety.Ground.IsLim K K') : Lim X X' → (∀ i, (K i).const (X i)) → K'.const X'
  | ⟨_, a⟩, h => k.const ▸ a ▸ SubField.uprod_ultralimit (.of_forall h)

theorem of_on (c : U.Countable) (h : ∀ i, On U (X i)) : Lim X (ulim 𝒰 X) := ⟨.of_on c h, rfl⟩

theorem exists_map (c : U.Countable) (h : ∀ i, On U (f i).graph) : ∃ f' : (FieldUltraproduct 𝒰 E).Map n n', Lim (fun i => (f i).graph) f'.graph :=
  have := HasLim.of_on c h
  ⟨.ofGraph (ulim 𝒰 fun i => (f i).graph) (by rw [← ultralimit_map₂]; simp) (by rw [← ultralimit_comap]; simp), this, by simp⟩

end Cycle.Lim

variable (K) in
structure Tuple.IsLim (T : ∀ i, Tuple (E i) G (Z i) ι) (T' : Tuple (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι) : Prop where
  mem (i a) : (T i).frame a ∈ (K i).frames
  frame (a) : Frame.IsLim 1 (fun i => (T i).frame a) (T'.frame a)

namespace Tuple.IsLim
variable {T : ∀ i, Tuple (E i) G (Z i) ι} {T' : Tuple (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι} (h : IsLim K T T')
include h

theorem space : Lim (fun i => (T i).space) T'.space := .finsetInf (fun a => ⟨(h.frame a).hasLim_space, (h.frame a).space.symm⟩) _
theorem sites (i) : (T i).sites ⊆ T'.sites := Set.iUnion_mono fun a => (h.frame a).sites i
theorem width (i a) : ((T i).frame a).width = (T'.frame a).width := ((h.frame a).width i).trans (one_mul _)
theorem unit : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 T'.unit) := tendsto_finsetProd _ fun a _ => by simpa using (h.frame a).tendsto_unit

end Tuple.IsLim

theorem Variety.Ground.IsLim.exists_tuple (k : IsLim K K') {T' : Tuple (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι} (m : ∀ a, T'.frame a ∈ K'.frames) :
    ∃ T, Tuple.IsLim K T T' := by
  choose T t h using fun a => k.frames (m a)
  exact ⟨fun i => ⟨(T · i), fun a b n => (h a).disjoint (h b) (T'.disjoint n) i⟩, fun _ _ => t .., h⟩

namespace Cycle

variable (K) in
structure Stop.IsLim (T : ∀ i, Stop (E i) G (Z i) ι) (T' : Stop (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι) : Prop where
  tuple : Tuple.IsLim K (fun i => (T i).toTuple) T'.toTuple
  cell (i) : (T i).cell = T'.cell

variable (K) in
inductive LimPath : (∀ i, List (Stop (E i) G (Z i) ι)) → List (Stop (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι) → Prop
  | nil : LimPath (fun _ => []) []
  | cons {T T' l l'} : Stop.IsLim K T T' → LimPath l l' → LimPath (fun i => T i :: l i) (T' :: l')

variable (K) in
structure Term.IsLim (Y : ∀ i, Term (E i) G (Z i) ι n) (Y' : Term (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι n) : Prop where
  stop : Stop.IsLim K (fun i => (Y i).toStop) Y'.toStop
  source : Lim (fun i => (Y i).source) Y'.source
  rel : Lim (fun i => (Y i).rel) Y'.rel

variable (K) in
structure Complex.IsLim (Y : ∀ i, Complex (E i) G (Z i) ι n) (Y' : Complex (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι n) : Prop where
  term (a) : Term.IsLim K (fun i => (Y i).term a) (Y'.term a)
  d (a) : Lim (fun i => ((Y i).d a).graph) (Y'.d a).graph

variable (k : Variety.Ground.IsLim K K') {T : ∀ i, Stop (E i) G (Z i) ι} {T' : Stop (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι} {M : ∀ i, Tuple (E i) G (Z i) κ}
  {M' : Tuple (FieldUltraproduct 𝒰 E) G (∀ i, Z i) κ} {l : ∀ i, List (Stop (E i) G (Z i) ι)} {l' : List (Stop (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι)} {π : ι → κ}

structure Stop.Joins {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (S : Variety Ω G P) (T : Stop Ω G P ι) (M : Tuple Ω G P κ) (π : ι → κ) :
    Prop where
  disjoint : Disjoint T.sites M.sites
  fits (a) : S.Fits (T.frame a) (T.cell a)
  fits' (a) : S.Fits (M.frame (π a)) (T.cell a)

section
include k

theorem Stop.IsLim.lim_edgeDiagonal (t : IsLim K T T') (m : Tuple.IsLim K M M') (j : T'.Joins V' M' π) (g) : Lim (fun i => (T i).edgeDiagonal (M i) π g) (T'.edgeDiagonal M' π g) :=
  .finsetSup (fun a => (t.tuple.space.inf m.space).inf ⟨((m.frame _).translate _).hasLim_D (t.tuple.frame a) _, by
    simp only [t.cell]
    exact (k.D_eq (fun i => (K i).translate_mem (m.mem i _) _) (t.tuple.mem · a) ((m.frame _).translate _) (t.tuple.frame a)
      (j.disjoint.symm.mono (M'.subset_sites _) (T'.subset_sites a)) ((j.fits' a).translate _) (j.fits a)).symm⟩) _

theorem Stop.IsLim.isSlim (t : IsLim K T T') (s : T'.IsSlim K' v) (i) : (T i).IsSlim (K i) v :=
  ⟨t.tuple.mem i, fun a => t.tuple.width i a ▸ s.width a, t.cell i ▸ k.nhd_eq i ▸ s.small, t.cell i ▸ k.bound_eq i ▸ s.peak⟩

theorem IsPath.exists_limPath (p : IsPath K' v U l') : ∃ l, LimPath K l l' := by
  induction l' generalizing U with
  | nil => exact ⟨_, .nil⟩
  | cons T' l' i => exact have ⟨T, t⟩ := k.exists_tuple p.1.mem; ⟨_, .cons (T := fun i => ⟨T i, T'.cell⟩) ⟨t, fun _ => rfl⟩ (i p.2.2).choose_spec⟩

theorem LimPath.isPath (h : LimPath K l l') (p : IsPath K' v U l') (i) : IsPath (K i) v U (l i) := by
  induction h generalizing U with
  | nil => trivial
  | cons t _ j => exact ⟨t.isSlim k p.1 i, p.2.1.mono_right (t.tuple.sites i), (j p.2.2).anti (Set.union_subset_union_right _ (t.tuple.sites i))⟩

end

theorem LimPath.length (h : LimPath K l l') (i) : (l i).length = l'.length := by induction h <;> simp [*]
theorem LimPath.sites (h : LimPath K l l') (i) : sitesOf (l i) ⊆ sitesOf l' := by
  induction h with | nil => rfl | cons t _ j => exact Set.union_subset_union (t.tuple.sites i) j
theorem LimPath.append {p p'} (h : LimPath K l l') (q : LimPath K p p') : LimPath K (fun i => l i ++ p i) (l' ++ p') := by
  induction h with | nil => exact q | cons t _ j => exact j.cons t

namespace Term.IsLim
variable {Y : ∀ i, Term (E i) G (Z i) ι n} {Y' : Term (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι n} (h : IsLim K Y Y')
include h

theorem top : Lim (fun i => (Y i).top) Y'.top := h.source.inf h.stop.tuple.space.pow
theorem free : IsLim K (fun i => (Y i).free) Y'.free := ⟨h.stop, h.source, .bot⟩

include k

theorem null (m : Tuple.IsLim K M M') (j : Y'.Joins V' M' π) (g) : Lim (fun i => (Y i).null (M i) π g) (Y'.null M' π g) :=
  (h.rel.inf m.space.pow).sup (h.top.inf (h.stop.lim_edgeDiagonal k m j g).pow)

theorem number (m : Tuple.IsLim K M M') (j : Y'.Joins V' M' π) (g) : Tendsto (fun i => (Y i).number (M i) π g) 𝒰 (𝓝 (Y'.number M' π g)) :=
  ((h.top.inf m.space.pow).exc (h.null k m j g)).div m.unit M'.unit_pos.ne'

theorem hang (t : Stop.IsLim K T T') (j : Y'.Joins V' T'.toTuple id) : IsLim K (fun i => (Y i).hang (T i)) (Y'.hang T') := ⟨t, h.top, h.null k t.tuple j 1⟩

theorem along (q : LimPath K l l') (s : Y'.IsSlim K' v) (p : IsPath K' v Y'.sites l') : IsLim K (fun i => (Y i).along (l i)) (Y'.along l') := by
  induction q generalizing Y Y' with
  | nil => exact h
  | cons t _ j => exact j (h.hang k t ⟨p.2.1, s.fits s, s.fits p.1⟩) p.1 (p.2.2.anti Set.subset_union_right)

theorem after (q : LimPath K l l') (s : Y'.IsSlim K' v) (p : IsPath K' v Y'.sites l') (a) :
    IsLim K (fun i => (Y i).piece (l i) a) (Y'.piece l' a) ∧ IsLim K (fun i => (Y i).syzygy (l i) a) (Y'.syzygy l' a) := by
  induction a generalizing Y Y' l l' with
  | zero => simp only [Term.after]; exact ⟨h.free.along k q s p, h.along k q s p⟩
  | succ a j =>
    obtain _ | ⟨t, q⟩ := q
    · exact ⟨⟨h.stop, .bot, .bot⟩, h.stop, .bot, .bot⟩
    · exact j (Y := fun i => (Y i).next _) (Y' := Y'.next _) ⟨t, h.rel, h.rel.inf (h.stop.lim_edgeDiagonal k t.tuple ⟨p.2.1, s.fits s, s.fits p.1⟩ 1).pow⟩ q p.1
        (p.2.2.anti Set.subset_union_right)

theorem koszul (q : LimPath K l l') (s : Y'.IsSlim K' v) (p : IsPath K' v Y'.sites l') : Complex.IsLim K (fun i => (Y i).koszul (l i)) (Y'.koszul l') :=
  ⟨fun a => by simpa only [koszul_term] using (h.after k q s p a).1, fun _ => by
    have e {L : Lin} : (1 : L.Map n n).graph = (⊥ : L.Sub n).comap (.fst - .snd) := by ext; simp [Lin.Map.mem_graph, sub_eq_zero]
    simp only [Term.koszul, e]; exact ⟨inferInstance, by rw [ultralimit_comap, ultralimit_bot]⟩⟩

theorem valid (y : ∀ i, (Y i).Valid (K i) U) (s : Y'.IsSlim K' v) (e : ∀ i, (Y i).sites = Y'.sites) : Y'.Valid K' U :=
  ⟨s.mem, s.fits s, ⟨h.source.const k fun i => (y i).const.1, h.rel.const k fun i => (y i).const.2⟩,
    (nonempty_of_neBot (𝒰 : Filter I)).elim fun i => e i ▸ (y i).sites, h.source.on fun i => e i ▸ (y i).on_source, h.rel.on fun i => (y i).on_rel,
    h.rel.le h.top fun i => (y i).rel_le⟩

end Term.IsLim

namespace Complex.IsLim
variable {Y : ∀ i, Complex (E i) G (Z i) ι n} {Y' : Complex (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι n} (h : IsLim K Y Y')
include h

theorem bounds (a) : Lim (fun i => (Y i).bounds a) (Y'.bounds a) := (h.term a).rel.sup ((h.d a).image (h.term _).top)
theorem coker (a) : Term.IsLim K (fun i => (Y i).coker a) (Y'.coker a) := ⟨(h.term a).stop, (h.term a).source, h.bounds a⟩

theorem homology (a) : Tendsto (fun i => (Y i).homology a) 𝒰 (𝓝 (Y'.homology a)) :=
  Lim.exc (match a with | 0 => (h.term 0).top | a + 1 => (h.term _).top.inf ((h.d a).preimage (h.term a).rel)) (h.bounds a)

include k

theorem gap {M : ∀ i, Tuple (E i) G (Z i) ι} {M'} (m : Tuple.IsLim K M M') (j : Y'.Joins V' M' id) (a) :
    Tendsto (fun i => (Y i).gap (M i) a) 𝒰 (𝓝 (Y'.gap M' a)) :=
  (homology (K := K) (Y := fun i => (Y i).hang ⟨M i, 0⟩) (Y' := Y'.hang ⟨M', 0⟩)
    ⟨fun a => (h.term a).hang k (T := fun i => ⟨M i, 0⟩) (T' := ⟨M', 0⟩) ⟨m, fun _ => rfl⟩ j, h.d⟩ a).div m.unit M'.unit_pos.ne'

theorem valid (y : ∀ i, (Y i).Valid (K i) U) (s : Y'.IsSlim K' v) (e : ∀ i, (Y i).sites = Y'.sites) : Y'.Valid K' U :=
  ⟨fun a => (h.term a).valid k (fun i => (y i).term a) s e, fun a => (h.d a).const k fun i => (y i).const a, fun a => (h.d a).on fun i => e i ▸ (y i).on_d a,
    fun a => ((h.d a).image (h.term _).source).le (h.term a).source fun i => (y i).source a,
    fun a => ((h.d a).image (h.term _).rel).le (h.term a).rel fun i => (y i).rel a,
    fun a => ((h.d a).image ((h.d _).image (h.term _).top)).le (h.term a).rel fun i => (y i).square a⟩

end Complex.IsLim

theorem Complex.exists_isLim {Y : ∀ i, Complex (E i) G (Z i) ι n} (y : ∀ i, (Y i).Valid (K i) U) (c : U.Countable)
    (t : Stop.IsLim K (fun i => (Y i).toStop) T') : ∃ Y' : Complex (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι n, Y'.toStop = T' ∧ IsLim K Y Y' := by
  choose d h using fun a => Lim.exists_map (𝒰 := 𝒰) c fun i => On.mono ((y i).on_d a) Set.sdiff_subset
  exact ⟨⟨T', _, _, d⟩, rfl, fun a => ⟨t, .of_on c fun i => On.mono ((y i).term a).on_source Set.sdiff_subset, .of_on c fun i => ((y i).term a).on_rel⟩, h⟩

include k in
theorem Term.IsLim.onPath {Y : ∀ i, Term (E i) G (Z i) ι n} {Y'} (h : IsLim K Y Y') (q : LimPath K l l') (p : IsPath K' v ∅ l') (c : U.Countable)
    (s : ∀ {t t'}, LimPath K t t' → (∀ i, t i <:+ l i) → t' <:+ l' → ∀ i, sitesOf (t i) = sitesOf t') (e : ∀ T ∈ l'.getLast?, Y'.toStop = T)
    (o : ∀ᶠ i in 𝒰, (Y i).OnPath (K i) U (l i)) : Y'.OnPath K' U l' := by
  induction q with
  | nil => simpa [OnPath] using o.exists
  | @cons T T' l l' t q j =>
  simp only [OnPath, List.suffix_cons_iff, or_and_right, exists_or, 𝒰.eventually_or] at o ⊢
  refine o.imp (fun o => ⟨_, _, rfl, ?_⟩) (j (p.2.2.anti (by simp))
    (fun a b c => s a (fun i => (b i).trans (List.suffix_cons ..)) (c.trans (List.suffix_cons ..))) fun T m => e T (List.mem_getLast?_cons m))
  have z (i) : ∃ X : (E i).Sub n, (K i).const X ∧ On (U \ sitesOf (T' :: l')) X ∧ ((∃ M m, M :: m = T i :: l i ∧ ∃ X, (K i).const X ∧
      On (U \ sitesOf (M :: m)) X ∧ Y i = (Term.mk M X ⊥).along m) → Y i = (Term.mk (T i) X ⊥).along (l i)) := by
    by_contra! z
    obtain ⟨_, _, ⟨⟩, X, a, b, e⟩ := (z ⊥ (Class.bot _) (Class.bot _)).1
    exact (z X a (s (q.cons t) (fun _ => List.suffix_refl _) (List.suffix_refl _) i ▸ b)).2 e
  choose X a b z using z
  have x := Lim.of_on (𝒰 := 𝒰) (c.mono Set.sdiff_subset) b
  have y := (IsLim.mk (Y := fun i => ⟨T i, X i, ⊥⟩) (Y' := ⟨T', _, ⊥⟩) t x .bot).along k q p.1 (p.2.2.anti Set.subset_union_right)
  refine ⟨_, x.const k a, x.on b, ?_⟩
  suffices ∀ A B : Term (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι n, A.toStop = B.toStop → A.source = B.source → A.rel = B.rel → A = B from
    this _ _ (e _ (by simp [along_toStop, List.getLast?_cons])) (h.source.congr y.source (o.mono fun i m => by rw [z i m]))
      (h.rel.congr y.rel (o.mono fun i m => by rw [z i m]))
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟩ ⟨⟩ ⟨⟩; rfl

end Cycle
end SteinbergForms
