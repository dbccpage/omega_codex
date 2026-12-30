import Gln.GaussianModel.Foundations.Lines.LatticeModel.Span.QuotientFactorRemoval

noncomputable section
namespace GaussianFoundations.Lines.Span
open Lin.Sub Filter Topology Equiv Galois
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι κ κ' : Type} [Finite ι] [Finite κ] [Finite κ'] {R S : Set Site}

@[simps] def exchange {ι κ μ : Type} : (ι × κ) × μ ≃ (ι × μ) × κ :=
  ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩

structure Trial (Ω : Lin) [Tensor Ω] (ι : Type) [Finite ι] (R S : Set Site) where
  {μ : Type}
  [finite : Finite μ]
  (V V' : Ω.Sub μ)
  Z : Ω.Sub (ι × μ)
  on_V : On (R ∪ S)ᶜ V
  on_V' : On (R ∪ S)ᶜ V'
  on_Z : On Sᶜ Z
  le : V' ≤ V
  le_Z : V'.right ι ≤ Z

attribute [instance] Trial.finite

namespace Trial
variable (t : Trial Ω ι R S) {Y Y' : Ω.Sub (ι × κ)} {K K' : Ω.Sub κ}

def up (Y : Ω.Sub (ι × κ)) : Ω.Sub ((ι × t.μ) × κ) := (Y.tens t.V).reindex exchange
def box (K : Ω.Sub κ) : Ω.Sub ((ι × t.μ) × κ) := t.Z.left κ ⊔ K.right _
def err (Y : Ω.Sub (ι × κ)) (K : Ω.Sub κ) : ℝ := exc (t.up Y) (t.box K)

theorem box_mono (h : K ≤ K') : t.box K ≤ t.box K' := sup_le_sup_left (right_mono h) _

theorem err_self (K : Ω.Sub κ) : t.err (K.right ι) K = 0 :=
  excess_eq_zero₂.2 (le_sup_of_le_right fun x m => mem_right.2 fun p => mem_right.1 ((mem_tens.1 (mem_reindex.1 m)).1 p.2) p.1)

theorem err_sup (o : On (R ∪ S) Y) (o' : On (R ∪ S) Y') : t.err (Y ⊔ Y') (K ⊔ K') ≤ t.err Y K + t.err Y' K' := by
  refine le_trans (excess_mono₃ ?_ (sup_le (t.box_mono le_sup_left) (t.box_mono le_sup_right))) (excess_sup_sup ..)
  rw [up, sup_tens ⟨_, o, t.on_V⟩ ⟨_, o', t.on_V⟩, reindex_sup]; rfl

theorem err_inf (o : On S K) (o' : On S K') : t.err (Y ⊓ Y') (K ⊓ K') ≤ t.err Y K + t.err Y' K' := by
  refine le_trans (excess_mono₃ (le_inf ?_ ?_) ?_) (excess_inf_inf ..)
  · unfold up; grw [inf_le_left]
  · unfold up; grw [inf_le_right]
  · simpa only [tens_top, top_tens, box] using (isProduct_tens.flip.layer_inf Indep.top_left (On.indep_compl o t.on_Z).symm
      Indep.top_left (On.indep_compl o' t.on_Z).symm le_top).ge

theorem err_map (o : On (R ∪ S) Y) (f : Mat κ κ') : t.err (Y.map (f.right ι)) (K.map f) ≤ t.err Y K := by
  refine le_trans (excess_mono₃ (fun x m => ?_) ?_) (excess_map_le₃ (f.right _) ..)
  · rw [up, map_tens ⟨_, o, t.on_V⟩, mem_reindex] at m
    obtain ⟨y, m, e⟩ := Lin.Sub.mem_map.1 m
    exact ⟨y ∘ exchange, mem_reindex.2 m, funext fun p => by simpa using congrFun e (exchange p)⟩
  · rw [box, Lin.Sub.map_sup, ← right_map]; exact sup_le_sup_right (map_le_iff.2 (left_le_comap ..)) _

theorem err_comap (o : On S K) (f : Mat κ' κ) : t.err (Y.comap (f.right ι)) (K.comap f) ≤ t.err Y K := by
  have e {κ : Type} [Finite κ] (K : Ω.Sub κ) : t.box K = (K.left _ ⊔ t.Z.right κ).reindex (.prodComm ..) := by
    rw [reindex_sup, box, sup_comm]; congr 1 <;> ext <;> simp
  refine le_trans (excess_mono₃ (fun x m => ?_) fun x m => ?_) (excess_comap_le₄ (f.right _) ..)
  · obtain ⟨a, b⟩ := mem_tens.1 (mem_reindex.1 m)
    exact Lin.Sub.mem_comap.2 (mem_reindex.2 (mem_tens.2 ⟨by simpa using a, fun p => by simpa using fun_app_mem f (fun k => b (p.1, k)) p.2⟩))
  · rw [e, ← comap_left_sup_right ⟨_, o, t.on_Z⟩]; simpa [e] using m

theorem err_perm {g : Perm Site} (f : ∀ s ∉ S, g s = s) : t.err (perm g Y) (perm g K) = t.err Y K := by
  refine .trans ?_ ((perm g).excess_hom_eq ..)
  simp only [err, up, box, Lax.map_reindex, perm_tens, Hom.map_sup, Lax.map_left, Lax.map_right, On.fixed t.on_Z f,
    On.fixed t.on_V fun s m => f s (m ∘ .inr)]

theorem err_bot_le (o : On (R ∪ S) Y) (o' : On (R ∪ S) Y') (k : On S K) :
    t.err Y' ⊥ ≤ (exc Y' Y + Nat.card ι * rk K) * exc t.V t.V' + t.err Y K := by
  have a : t.err Y' ⊥ ≤ exc Y' Y * exc t.V t.V' + t.err Y ⊥ := by
    have l : (t.V'.right (ι × κ)).reindex exchange ≤ t.box ⊥ :=
      le_sup_of_le_left fun x m => mem_left.2 fun k => t.le_Z (mem_right.2 fun i => mem_right.1 (mem_reindex.1 m) (i, k))
    rw [excess_of_ge₂ t.le, ← exc_right_sup_tens ⟨_, o', t.on_V⟩ ⟨_, o', t.on_V'⟩ ⟨_, o, t.on_V⟩ ⟨_, o, t.on_V'⟩ t.le, ← excess_reindex _ _ exchange,
      reindex_sup, reindex_sup]
    exact (excess_triangle₄ ..).trans (add_le_add (excess_mono₃ le_sup_right le_rfl) ((excess_sup_le₂ ..).trans_eq (by rw [excess_eq_zero₂.2 l, zero_add]; rfl)))
  have split (Y) : t.err Y ⊥ = t.err Y K + exc (t.up Y ⊓ t.box K) (t.box ⊥) := by
    simp only [err, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (t.box_mono (bot_le (a := K)))]; ring
  have top {K : Ω.Sub κ} (k : On S K) : t.err ⊤ K = exc (t.V.right ι) t.Z * exc ⊤ K := by
    rw [← excess_tensor₂ (Class.right _ (On.mono t.on_V (by simp))) t.on_Z (Class.top _) (by rwa [compl_compl]), err]
    congr 1; ext; simpa [up] using forall_comm
  have b : exc (t.up Y ⊓ t.box K) (t.box ⊥) ≤ exc (t.up ⊤ ⊓ t.box K) (t.box ⊥) := by unfold up; gcongr; exact le_top
  have c : exc (t.V.right ι) t.Z ≤ Nat.card ι * exc t.V t.V' := (excess_mono₃ le_rfl t.le_Z).trans_eq (excess_right₃ ..)
  have e := split ⊤
  rw [top k, top (Class.bot _), excess_bot₂, excess_of_ge₂ le_top] at e
  nlinarith [split Y, rk_nonneg K]

theorem err_left (W : Ω.Sub ι) : t.err (W.left Unit) ⊥ = exc (W.tens t.V) t.Z := by
  have : t.up (W.left Unit) = (W.tens t.V).left Unit := by ext; simp [up, Unique.forall_iff]
  simp [err, box, this]

end Trial

theorem exists_span [Complete Ω] (j : SitedFieldEmbedding Ω Ω') (d : Disjoint R S) (u : S.Countable → S = ∅) {X : Ω.Sub (ι × κ)} {K : Ω.Sub κ}
    (oX : On (R ∪ S) X) (oK : On S K) : ∃ W : Ω.Sub ι, On R W ∧ X ≤ W.left κ ⊔ K.right ι ∧
      ∀ η > 0, ∃ C, ∀ t : Trial Ω' ι R S, exc ((j W).tens t.V) t.Z ≤ η * exc t.V t.V' + C * t.err (j X) (j K) := by
  let Small (a : Trial Ω' ι R S → ℝ) := ∀ η > 0, ∃ C, ∀ t, a t ≤ η * exc t.V t.V' + C * t.err (j X) (j K)
  have mono {a b} (h : Small a) (l : ∀ t, b t ≤ a t) : Small b := fun η p => (h η p).imp fun _ h t => (l t).trans (h t)
  have add {a b c} (h : Small a) (k : Small b) (l : ∀ t, c t ≤ a t + b t) : Small c := fun η p => by
    obtain ⟨C, h⟩ := h _ (half_pos p); obtain ⟨D, k⟩ := k _ (half_pos p)
    exact ⟨C + D, fun t => by linarith [h t, k t, l t]⟩
  have keep {g : Perm Site} (f : ∀ s ∉ S, g s = s) {T} (l : S ⊆ T) : g '' T ⊆ T := Set.image_subset_iff.2 fun s m =>
    by_contra fun n => n ((congrArg (· ∈ T) (g.injective (f _ fun m => n (l m)))).mpr m)
  have h : IsControl R S fun (Y : Ω.Sub (ι × _)) K => (On (R ∪ S) Y ∧ On S K) ∧ Small fun t => t.err (j Y) (j K) :=
    { sites := And.left
      self o := ⟨⟨Class.right _ (On.inr o), o⟩, fun η p => ⟨0, fun t => by simp [t.err_self, p]⟩⟩
      sup a b := ⟨⟨Class.sup _ a.1.1 b.1.1, Class.sup _ a.1.2 b.1.2⟩, add a.2 b.2 fun t => by simpa using t.err_sup (j.on a.1.1) (j.on b.1.1)⟩
      inf a b := ⟨⟨Class.inf _ a.1.1 b.1.1, Class.inf _ a.1.2 b.1.2⟩, add a.2 b.2 fun t => by simpa using t.err_inf (j.on a.1.2) (j.on b.1.2)⟩
      map f _ _ a := ⟨⟨Class.map _ a.1.1, Class.map _ a.1.2⟩, mono a.2 fun t => by simpa using t.err_map (j.on a.1.1) f⟩
      comap f _ _ a := ⟨⟨Class.comap _ a.1.1, Class.comap _ a.1.2⟩, mono a.2 fun t => by simpa using t.err_comap (j.on a.1.2) f⟩
      copy f a := ⟨⟨On.mono (On.image a.1.1 _) (keep f Set.subset_union_right), On.mono (On.image a.1.2 _) (keep f le_rfl)⟩,
        mono a.2 fun t => by simp [t.err_perm f]⟩
      limit := by
        intro Y K W a lim z
        have o := On.of_tendsto lim (.of_forall fun n => (a n).1.1)
        refine ⟨⟨o, Class.bot _⟩, fun η p => ?_⟩
        obtain ⟨n, l⟩ := (((((continuous_excess₃ (continuous_const (y := W)) continuous_id).tendsto _).comp lim).add
          (z.const_mul (Nat.card ι : ℝ))).eventually_le_const (u := η / 2) (by simpa using p)).exists
        refine ((a n).2 _ (half_pos p)).imp fun C h t => ?_
        have := t.err_bot_le (j.on (a n).1.1) (j.on o) (j.on (a n).1.2)
        rw [j.excess_hom_eq, j.rk_eq] at this
        simp only [Function.comp, id, Lax.map_bot] at l h ⊢
        nlinarith [h t, exc_nonneg t.V t.V'] }
  obtain ⟨W, o, w, l⟩ := h.exists_span (κ := κ) u d
  exact ⟨W, o, l ⟨⟨oX, oK⟩, fun η p => ⟨1, fun t => by simp [p]⟩⟩, mono w.2 fun t => by simp [t.err_left]⟩

end GaussianFoundations.Lines.Span
