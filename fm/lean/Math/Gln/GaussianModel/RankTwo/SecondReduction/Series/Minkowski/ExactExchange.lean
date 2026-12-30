import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Defs
import Gln.GaussianModel.Foundations.Galois.Roots.Limit
import Gln.GaussianModel.Foundations.Places.Values
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
open GaussianFoundations.Integers (constants)

variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] {ι κ : Type} [Finite ι] [Finite κ] {S Q : Set Site} {ε : ℝ}

namespace Residue
variable (x : Residue L Ω) (X : L.Sub ι)

def ofFEmb (j : SitedFieldEmbedding L Ω) : Residue L Ω := ⟨j.toPoint, fun f _ _ => j.map_map f _⟩

variable (L) in
abbrev refl : Residue L L := ofFEmb (.id L)

def place [Sheaves L] [Places L] (v : L.Place) : Residue L (Places.Fib v) := ⟨⟨Places.val v, Places.val_perm v⟩, fun f _ => Places.val_map v f⟩

def push (j : SitedFieldEmbedding Ω Ω') : Residue L Ω' := ⟨⟨⟨j.toLax.comp x.toLax, by simp⟩, by simp⟩, fun f _ n => by simp [x.map_neutral f n]⟩

@[simp] theorem ofFEmb_apply (j : SitedFieldEmbedding L Ω) : ofFEmb j X = j X := rfl
@[simp] theorem place_apply [Sheaves L] [Places L] (v : L.Place) : place v X = Places.val v X := rfl
@[simp] theorem push_apply (j : SitedFieldEmbedding Ω Ω') : x.push j X = j (x X) := rfl

def const : PartialFieldEmb (constants L) Ω :=
  PPoint.toPartialFieldEmb ⟨x.toPSpec _, fun _ _ _ => x.map_perm ..⟩ fun _ _ X Y a b => by
    change _ ≤ rk (x X ⊔ x Y)
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← x.map_neutral _ (Neutral.prod a b), x.rk_eq]

@[simp] theorem const_apply : x.const X = x X := rfl

theorem isPacking {A : L.Sub (ι ⊕ Unit)} (n : Neutral A) (p : IsPacking A) : IsPacking (x A) := by
  obtain ⟨A, rfl⟩ := (constants L).exists_incl n
  exact (SubField.isPacking_of_emb _ p).hom (x.const.compEmb (constants L).incl.toEmb fun _ _ => (constants L).incl_mem).toHom

theorem map_turn {A : L.Sub (Unit ⊕ Unit)} (n : Neutral A) (p : IsPacking A) (y : Residue L Ω') (φ : Spec Ω Ω') (e : φ (x A) = y A) (J : Ω.Sub ι) :
    φ (turn (x A) J) = turn (y A) (φ J) := by
  have a := (x.isPacking n p).along ι; have b := (y.isPacking n p).along ι
  have l : φ (packAlong ι (x A)) = packAlong ι (y A) := by
    refine φ.eq_of_le (fun _ m => mem_inter.2 fun i => e ▸ φ.le_comap (fun _ m => mem_inter.1 m i) m) ?_
    have r {Ω : Lin} [Tensor Ω] {Ψ : Ω.Sub (ι × Unit ⊕ ι)} {Q} (a : Packs Ψ Q) : rk Ψ = Nat.card ι := by
      rw [← rk_map_snd_add, a.map_snd, bot_unique (a := Ψ.comap .inl) fun _ m => mem_bot.2 ((a.zero_iff (mem_comap_inl.1 m)).2 rfl)]; simp [rk_bot]
    rw [r a, r b]
  obtain ⟨u, s⟩ := Hall.exists_emb (x.isPacking n p); obtain ⟨v, t⟩ := Hall.exists_emb (y.isPacking n p)
  refine φ.eq_of_ge ?_ (by simp [s, t])
  have := φ.relImage_le (R := packAlong ι (x A)) (X := J.left Unit)
    (by rw [a.map_fst, eq_of_le_of_rk_le le_top (by simp [(x.isPacking n p).rk_base] : rk ⊤ ≤ rk (packBase (x A)))]; simp)
    (by rw [l, bot_unique (a := (packAlong ι (y A)).comap .inr) fun _ m => mem_bot.2 ((b.zero_iff (mem_comap_inr.1 m)).1 rfl)]; simp [rk_bot])
  simpa only [l, relImage, turn, pack, inf_comm, Lax.map_left] using this

end Residue

namespace Exchange
variable (e : Exchange L S) (x : Residue L Ω) {J : Ω.Sub ι}

variable {e x} in
theorem exact_iff : e.Exact x J ↔ turn (x e.A) (perm e.σ J) = J := by
  obtain ⟨φ, s⟩ := Hall.exists_emb (x.isPacking e.neutral e.packing)
  exact ⟨fun h => eq_of_le_of_rk_le h (by simp [s]), le_of_eq⟩

def exact : Class Ω where
  Mem J := e.Exact x J
  top := by simp [Exact]
  inf := by obtain ⟨φ, s⟩ := Hall.exists_emb (x.isPacking e.neutral e.packing); simp +contextual [exact_iff, s]
  map := by obtain ⟨φ, s⟩ := Hall.exists_emb (x.isPacking e.neutral e.packing); simp +contextual [exact_iff, s]
  comap := by obtain ⟨φ, s⟩ := Hall.exists_emb (x.isPacking e.neutral e.packing); simp +contextual [exact_iff, s]

theorem closed_exact : (e.exact x).Closed := fun _ _ => by
  obtain ⟨φ, s⟩ := Hall.exists_emb (x.isPacking e.neutral e.packing)
  simp only [exact, exact_iff, s]; exact isClosed_eq (by fun_prop) continuous_id

theorem exact_off (o : On (S ∪ e.new)ᶜ J) : e.exact x J := exact_iff.2 <| by
  rw [On.fixed o e.fix]; exact (x.isPacking e.neutral e.packing).pack_left (On.indep_compl (x.on e.on_sites) o).symm

variable {e x} in
theorem Exact.point (h : e.Exact x J) (y : Residue L Ω') (φ : Galois.Point Ω Ω') (s : φ (x e.A) = y e.A) : e.exact y (φ J) := exact_iff.2 <| by
  rw [← φ.map_perm, ← x.map_turn e.neutral e.packing y φ.toSpec s, exact_iff.1 h]

theorem exact_of_turn_perm_eq {J : L.Sub ι} (h : turn e.A (perm e.σ J) = J) : e.exact x (x J) :=
  Exact.point (x := .refl L) h.le x x.toPoint rfl

open TopologicalSpace in
theorem exists_continuous [HasGeneral L] {R : Set Site} {α T : Type} [Countable α] [TopologicalSpace T] [SeparableSpace T] [Nonempty T] {ι : α → Type}
    [∀ a, Finite (ι a)] {J : ∀ a, T → L.Sub (ι a)} (c : ∀ a, Continuous (J a)) (s : S.Countable) (r : R.Countable) :
    ∃ e : Exchange L S, Disjoint R e.new ∧ ∀ a t, turn e.A (perm e.σ (J a t)) = J a t := by
  obtain ⟨e, d, h⟩ := HasGeneral.exists_exchange (fun p : α × ℕ => J p.1 (denseSeq T p.2)) s r
  refine ⟨e, d, fun a t => (exact_iff (e := e) (x := .refl L) (J := J a t)).1 ?_⟩
  exact (denseRange_denseSeq T).induction_on (p := fun t => e.exact (.refl L) (J a t)) t ((e.closed_exact (.refl L) (ι a)).preimage (c a)) fun n =>
    e.exact_of_turn_perm_eq (.refl L) (h (a, n))

end Exchange

theorem General.min_le {e : Exchange L S} {N G : L.Sub κ} (h : General e Q ε N G) (x : Residue L Ω) {J : Ω.Sub κ} (o : On S J) (j : e.Exact x J) :
    min (rk G) (exc (x N) J) ≤ exc (x G) J + ε := by
  obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_complete Ω
  have d := h.disjoint; have d' := e.disjoint
  obtain ⟨X, -, s, -, l⟩ := h.hall (x.push φ) (X := (⊤ : K.Sub Unit)) (J := (φ J).right Unit) (Class.top _)
    (Class.right _ (φ.on (On.mono o (by sites)))) (Class.right _ (j.point _ φ.toPoint rfl))
  replace s := s ∅ (Class.top _) (On.inl (Class.right _ (φ.on o)))
  have r := (On.indep_compl s (On.mono s (Set.empty_subset _))).rk_inf
  obtain rfl | n := eq_or_ne X ⊥
  · exact (min_le_left ..).trans (by simpa [rk_bot, excess_eq_zero₂.2] using l)
  obtain rfl : X = ⊤ := eq_of_le_of_rk_le le_top (by simp [show rk X = 1 by simpa [n] using r])
  exact (min_le_right ..).trans (by simpa using l)

end RankTwoForms.Integers
