import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PoleLengths
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.MaassForms.RichFields.Specialisation

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {Ω K : Lin} [Tensor Ω] [Tensor K] {α : Type} [Fintype α] {E : SubField Ω} {j : PartialFieldEmb E K}

def fan (o : α) (P : Ω.Sub Unit) (B : α → Ω.Sub Unit) : Ω.Sub (α × (Unit ⊕ Unit)) := P.comap (.pull fun _ => (o, .inl ())) ⊓
  Finset.univ.inf fun a => (B a).comap (.pull fun _ => (a, .inr ())) ⊓ .ker (.pull (fun _ : Unit => (a, .inl ())) - .pull fun _ => (o, .inl ()))

theorem rk_fan (o : α) (P B) (u : α → Ω.Map Unit Unit) :
    rk (.pi (fun a => (u a).graph) ⊓ fan o P B) = rk (P ⊓ Finset.univ.inf fun a => (u a).preimage (B a)) := by
  rw [← (Lin.Map.tuple fun a => Lin.Map.pair 1 (u a)).rk_image_eq _ fun x y e => funext fun i => by simpa using congrFun e (o, .inl i)]
  congr 1; ext x
  simp only [fan, Lin.Sub.mem_inf, Lin.Map.mem_image, mem_finsetInf]
  simp [sub_eq_zero]
  constructor
  · rintro ⟨g, p, h⟩
    have k (a) : u a (fun _ => x (o, .inl ())) = fun _ => x (a, .inr ()) := (h a).2 ▸ Lin.Map.mem_graph.1 (g a)
    refine ⟨_, ⟨p, fun a => k a ▸ (h a).1⟩, ?_⟩
    ext ⟨a, _ | _⟩
    exacts [(congrFun (h a).2 ()).symm, congrFun (k a) ()]
  · rintro ⟨y, h, rfl⟩; exact ⟨fun _ => Lin.Map.mem_graph.2 rfl, h.1, fun a => ⟨h.2 a, rfl⟩⟩

theorem excess_specialisation_le {u : α → Ω.Map Unit Unit} {u' : α → K.Map Unit Unit} (h : Specialises j (fun a => (u a).graph) fun a => (u' a).graph)
    {P} {B : α → _} (p : E P) (b : ∀ a, E (B a)) :
    exc (j P) (Finset.univ.inf fun a => (u' a).preimage (j (B a))) ≤ exc P (Finset.univ.inf fun a => (u a).preimage (B a)) := by
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty α
  · simp [exc]
  have m {Ω' : Lin} [Tensor Ω'] (f : SitedFieldEmbedding E.lin Ω') (P B) : f (fan o P B) = fan o (f P) (f <| B ·) := by simp [fan]
  obtain ⟨P, rfl⟩ := E.exists_incl p
  choose B e using fun a => E.exists_incl (b a)
  have := h.le_pi (fun _ => 1) id (E.incl_mem (fan o P B))
  rw [← j.toFEmb_apply, m, m] at this
  simp only [perm_one, id, rk_fan, j.toFEmb_apply, e] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, j.rk_eq p]; linarith

theorem image_specialises {u : Ω.Map Unit Unit} {u' : (K.Map Unit Unit)ˣ} (h : Specialises j (fun _ : Unit => u.graph) fun _ => u'.1.graph)
    {X} (x : E X) (e : u.image X = X) : u'.1.image (j X) = j X := by
  have := excess_specialisation_le h x fun _ => x
  simp only [Finset.univ_unique, Finset.inf_singleton, excess_eq_zero₂.2 (Lin.Map.image_le_iff.1 e.le)] at this
  exact eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 (excess_eq_zero₂.1 (this.antisymm (exc_nonneg ..))))
    (u'.1.rk_image_eq _ (Function.LeftInverse.injective (g := u'.2) (DFunLike.congr_fun u'.4))).ge

theorem exists_unit [ValuedField K] {G : Type*} {A : G → Ω.Sub (Unit ⊕ Unit)} {A'} (h : Specialises j A A') (i : ∀ g, poleLen (A' g) = 0)
    (u : (Ω.Map Unit Unit)ˣ) {a b} (e : A a = u.1.graph) (e' : A b = u⁻¹.1.graph) :
    ∃ v : (K.Map Unit Unit)ˣ, v.1.graph = A' a ∧ v.1.act (ball 0) = ball 0 := by
  have k {g} {f : Ω.Map Unit Unit} (e : A g = f.graph) : ∃ v : K.Map Unit Unit, v.graph = A' g ∧ v.act (ball 0) ≤ ball 0 := by
    obtain ⟨v, e⟩ := exists_graph_of_poleLen (X := A' g) (by simp [i]) (by simp [h.rk_eq, e])
    have := le_of_fullLen ((poleLen_eq_fullLen _).symm.trans (i g)) le_rfl
    exact ⟨v, e, Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_lat_graph_fst.1 (e ▸ this m)).2⟩
  have inv {a b} (u : (Ω.Map Unit Unit)ˣ) {f g : K.Map Unit Unit} (e : A a = u.1.graph) (e' : A b = u⁻¹.1.graph) (p : f.graph = A' a) (q : g.graph = A' b) :
      g * f = 1 := by
    have s {L : Lin} (f g : L.Map Unit Unit) : f.graph.map (.pair .snd .fst) ≤ g.graph ↔ g * f = 1 := by
      rw [map_le_iff]
      exact ⟨fun l => DFunLike.ext _ _ fun x => by simpa using Lin.Map.mem_graph.1 (mem_comap.1 (@l (Sum.elim x (f x)) (Lin.Map.mem_graph.2 rfl))), fun l x m => by
        simpa [Lin.Map.mem_graph, ← Lin.Map.mem_graph.1 m] using DFunLike.congr_fun l fun i => x (.inl i)⟩
    have := h.excess_map_perm_le 1 1 (a := a) (b := b) (.pair .snd .fst)
    simp only [perm_one, e, e', ← p, ← q, excess_eq_zero₂.2 ((s ..).2 u.inv_mul)] at this
    exact (s ..).1 (excess_eq_zero₂.1 (this.antisymm (exc_nonneg ..)))
  obtain ⟨⟨f, p, l⟩, g, q, l'⟩ := And.intro (k e) (k e')
  refine ⟨⟨f, g, inv u⁻¹ e' e q p, inv u e e' p q⟩, p, l.antisymm ?_⟩
  simpa [← act_mul, inv u⁻¹ e' e q p] using act_mono f l'

end RankTwoForms.Integers.Series
