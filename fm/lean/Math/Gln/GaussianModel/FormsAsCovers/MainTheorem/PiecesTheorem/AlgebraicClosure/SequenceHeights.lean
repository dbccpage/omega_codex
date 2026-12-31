import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSequenceFields

noncomputable section

namespace FormsAsCovers.Summit.Closed.IsGeneric

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers Filter Topology
open Grand (Arith)
open Grand.Volume (Exact)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {F : CoverField L} [IsCover F] {ι κ I : Type} [Finite ι] [Finite κ] [Countable I]
  {k : SubField Ω} {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) (𝒮 : Ultrafilter I) {T T' γ δ ε : ℝ}

def Low (T ε : ℝ) (X : (FieldUltrapower 𝒮 Ω).Sub ι) : Prop := 0 < T ∧ ∃ Y, ulim 𝒮 Y = X ∧ ∀ᶠ i in 𝒮, h.Small T ε (Y i)

variable {h 𝒮} {X Y : (FieldUltrapower 𝒮 Ω).Sub ι}

theorem small_iff (p : 0 < T) {X : Ω.Sub ι} :
    h.Small T ε X ↔ ∃ Y, dist ((k ⊔ σ.range).incl Y) X ≤ ε ∧ ∀ b, Grand.Lower.tiltedCostHeight (h.surface.height b) T rfl Y ≤ ε * T := by
  simp only [Small, Grand.Lower.tiltedCostHeight_toFun, abs_of_pos p]

namespace Low

theorem mono (l : δ ≤ ε) (t : T ≤ T') : h.Low 𝒮 T δ X → h.Low 𝒮 T' ε X := by
  rintro ⟨p, X, rfl, s⟩
  refine ⟨p.trans_le t, X, rfl, s.mono fun i s => Small.mono (s.imp fun Y => .imp_right fun s b => ?_) (p.le.trans t) l⟩
  obtain ⟨B, bdl, -, -, e⟩ := exists_tiltHt p.le (Class.top Neutral) (le_top (a := (h.surface.height b).emb Y))
  have : dist B ((h.surface.height b).emb Y) ≤ δ := le_of_mul_le_mul_left (by linarith [ht_nonneg bdl, s b]) p
  exact (tiltHt_le (p.le.trans t) bdl _).trans (by nlinarith [s b])

theorem eventually {Y : I → Ω.Sub ι} (l : δ + dist X (ulim 𝒮 Y) < ε) : h.Low 𝒮 T δ X → ∀ᶠ i in 𝒮, h.Small T ε (Y i) := by
  rintro ⟨p, X, rfl, s⟩
  filter_upwards [s, ((tendsto_dist_ultralimit 𝒮 X Y).const_add δ).eventually_le_const l] with i ⟨Z, d, s⟩ l
  exact ⟨Z, by linarith [dist_triangle (SubField.incl _ Z) (X i) (Y i)], fun b => (s b).trans (by gcongr; linarith [dist_nonneg (x := X i) (y := Y i)])⟩

theorem near (s : h.Low 𝒮 T δ X) (l : δ + dist X Y < ε) : h.Low 𝒮 T ε Y := by obtain ⟨Y, -, rfl⟩ := exists_ultralimit_eq Y; exact ⟨s.1, Y, rfl, s.eventually l⟩

theorem const (p : 0 < T) : k.upow 𝒮 X → h.Low 𝒮 T 0 X := fun ⟨X, _, x, e⟩ => ⟨p, X, e, .of_forall fun i => (small_iff p).2 <|
  ((k ⊔ σ.range).exists_incl (SubField.sup_left (x i))).imp fun Y e =>
    ⟨by simp [e], fun _ => by rw [Grand.Lower.Cost.const _ (A := Y) ((congrArg (k ·) e).mpr (x i)), zero_mul]⟩⟩

theorem inf : h.Low 𝒮 T δ X → h.Low 𝒮 T ε Y → h.Low 𝒮 T (δ + ε) (X ⊓ Y) := by
  rintro ⟨p, X, rfl, a⟩ ⟨-, Y, rfl, b⟩
  refine ⟨p, _, ultralimit_inf X Y, ?_⟩
  simp only [small_iff p] at a b ⊢
  filter_upwards [a, b] with i ⟨A, d, a⟩ ⟨B, e, b⟩
  exact ⟨A ⊓ B, by grw [Hom.map_inf, dist_inf_inf, d, e], fun c => by grw [Grand.Lower.Cost.inf_le, a, b, add_mul]⟩

theorem map (f : Mat ι κ) : h.Low 𝒮 T ε X → h.Low 𝒮 T ε (X.map f) := by
  rintro ⟨p, X, rfl, a⟩
  refine ⟨p, _, ultralimit_map₂ X f, ?_⟩
  simp only [small_iff p] at a ⊢
  exact a.mono fun i ⟨A, d, a⟩ => ⟨A.map f, by grw [Hom.map_map, dist_map_le, d], fun c => (Grand.Lower.Cost.map_le ..).trans (a c)⟩

theorem comap (f : Mat κ ι) : h.Low 𝒮 T ε X → h.Low 𝒮 T ε (X.comap f) := by
  rintro ⟨p, X, rfl, a⟩
  refine ⟨p, _, ultralimit_comap X f, ?_⟩
  simp only [small_iff p] at a ⊢
  exact a.mono fun i ⟨A, d, a⟩ => ⟨A.comap f, by grw [Hom.map_comap, dist_comap_le, d], fun c => (Grand.Lower.Cost.comap_le ..).trans (a c)⟩

theorem relComp {μ : Type} [Finite μ] {R : (FieldUltrapower 𝒮 Ω).Sub (ι ⊕ κ)} {S : (FieldUltrapower 𝒮 Ω).Sub (κ ⊕ μ)} (r : h.Low 𝒮 T δ R) (s : h.Low 𝒮 T ε S) :
    h.Low 𝒮 T (δ + ε) (S.relComp R) := by
  rw [Lin.Sub.relComp, Lin.Sub.relSymm]; exact .map _ (.inf (r.comap _) ((s.comap _).comap _))

theorem mul {a b : Op (FieldUltrapower 𝒮 Ω)} (r : h.Low 𝒮 T δ a.graph) (s : h.Low 𝒮 T ε b.graph) : h.Low 𝒮 T (ε + δ) (a * b).graph := by
  rw [Op.graph_mul]; exact s.relComp r

theorem sub {a b : Op (FieldUltrapower 𝒮 Ω)} (r : h.Low 𝒮 T δ a.graph) (s : h.Low 𝒮 T ε b.graph) : h.Low 𝒮 T (δ + ε) (a - b).graph := by
  convert ((r.comap (.fst : Mat ((Unit ⊕ Unit) ⊕ Unit) _)).inf (s.comap (.pull (Sum.map .inl id)))).map
    (.pair (.pull (.inl ∘ .inl)) (.pull (.inl ∘ .inr) - .snd) : Mat _ (Unit ⊕ Unit))
  ext v
  have graph (a : Op (FieldUltrapower 𝒮 Ω)) v : v ∈ a.graph ↔ a (v (.inl ())) = v (.inr ()) := by rw [Lin.Sub.mem_iff_rel]; simp
  rw [Lin.Sub.mem_map, graph]
  refine ⟨fun e => ⟨Sum.elim (Sum.elim (v ∘ .inl) (a ∘ v ∘ .inl)) (b ∘ v ∘ .inl), by simp [graph], funext ?_⟩, ?_⟩
  · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [← e]
  · rintro ⟨w, m, rfl⟩; simp_all

theorem low_graph_ultraproductOpHom [Products Ω] [Exact k] {x : I → Op Ω} (p : 0 < T) (g : 0 < γ) (g1 : γ < 1) (c : ∀ᶠ i in 𝒮, IsNearSmallCombination k σ T (γ ^ 2) (x i)) :
    h.Low 𝒮 T (28 * γ) (ultraproductOpHom 𝒮 x).graph := ⟨p, _, (graph_ultraproductOpHom ..).symm, c.mono fun _ => h.small_graph_of_sq_approximation p g g1⟩

end FormsAsCovers.Summit.Closed.IsGeneric.Low
