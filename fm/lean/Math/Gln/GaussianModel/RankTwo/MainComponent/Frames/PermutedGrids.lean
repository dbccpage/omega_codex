import Gln.GaussianModel.RankTwo.MainComponent.Defs
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.LimitNets
import Gln.GaussianModel.RankTwo.Points.Cuts.RowFibreFilling

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Finset Equiv Points.Balance
open scoped BigOperators

variable {K : Lin} [Tensor K] [ValuedField K] {P Ω : Type} {w g : Weight P} {X : Samp K P} {a b η : ℝ}

@[reducible] def Axis.part (a : Axis) (n : ℕ) : Axis := ⟨n, a.ε, a.pos⟩

@[simp] theorem Axis.mass_map_part {a : Axis} {n} (e : Fin n ↪ a) (s) : a.mass (s.map e) = (a.part n).mass s := by simp [mass]

namespace Cone
variable {ρ γ : Axis} {S : Set Site} {μ : ℝ} {n n' : ℕ} (C : Cone K ρ γ S μ) (e : Fin n ↪ ρ) (e' : Fin n' ↪ γ) {ker : ρ → γ → K.Sub Unit}

theorem _root_.RankTwoForms.Component.IsFunction.select {f} (h : IsFunction S ker f) :
    IsFunction (ρ := ρ.part n) (γ := γ.part n') S (fun r c => ker (e r) (e' c)) f := ⟨h.1, h.2, fun _ _ => h.3 ..⟩

theorem sup_inf_select {α β} [Fintype α] [Fintype β] (e : α → β) (k : β → K.Sub Unit) {θ} :
    ball θ ⊔ sub (univ.inf k) ≤ ball θ ⊔ sub (univ.inf fun c => k (e c)) := sup_le_sup_left (sub.mono (Finset.le_inf fun _ _ => inf_le (mem_univ _))) _

theorem _root_.RankTwoForms.Component.Isolates.select {f w} (h : Isolates S ker f w) :
    Isolates (ρ := ρ.part n) (γ := γ.part n') S (fun r c => ker (e r) (e' c)) f w := fun θ p q s l r i =>
  (h θ p q (s.map e) (by simpa using l) _ (mem_map_of_mem e i)).imp fun _ h => ⟨h.1.select e e', fun r' i => by
    simpa using (h.2 _ (mem_map_of_mem e i)).trans (sup_inf_select e' _)⟩

@[simps] def select : Cone K (ρ.part n) (γ.part n') S μ where
  ker r c := C.ker (e r) (e' c)
  on_ker _ _ := C.on_ker ..
  exc_ker _ _ := C.exc_ker ..
  eqn s t := C.eqn (s.map e) (t.map e')
  isFunction h k := (C.isFunction (by simpa) (by simpa)).select e e'
  value {s t w} h k r c := by rw [C.value (by simpa) (by simpa)]; simp
  rows h := (C.rows (by simpa)).select e e'
  columns h := (C.columns (by simpa)).select e' e

variable {C}

theorem HasDiagonal.select (h : C.HasDiagonal) : (C.select e e').HasDiagonal := fun w θ p q t l =>
  (h w θ p q (t.map e') (by simpa using l)).imp fun _ ⟨f, a, b, c⟩ => ⟨f.select e e', fun _ _ => a .., fun _ i => (b _ (mem_map_of_mem e' i)).trans (sup_inf_select e _),
    fun r t l => (c (e r) (t.map e') (by simpa using l)).imp fun _ h => ⟨h.1.select e e', h.2.trans (sup_inf_select e' _)⟩⟩

theorem Multiplies.select {c} : C.Multiplies (e' c) η → (C.select e e').Multiplies c η
  | ⟨T, g, π, U, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h⟩ => ⟨T, g, π, U, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun _ => h _⟩

end Cone

namespace Frames

abbrev Orders := ∀ n, Perm (Fin n)

def orders : Weight Orders :=
  (ultrafilterLimitMean (hyperfilter ℕ)).bind fun N => (Weight.uniform (∀ n : Fin N, Perm (Fin n))).map fun π n => if h : n < N then π ⟨n, h⟩ else 1

theorem orders_apply {n} (f : Perm (Fin n) → ℝ) : (orders fun π => f (π n)) = 𝔼 π, f π := by
  rw [orders, Weight.bind_apply]
  refine ultrafilterLimitMean_eq (tendsto_const_nhds.congr' (((eventually_gt_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono fun N h => ?_))
  simp only [Weight.map_apply, h, Weight.uniform_apply, dite_true, ← Fintype.expect_eq_sum_div_card]
  rw [Fintype.expect_equiv (piSplitAt (⟨n, h⟩ : Fin N) fun i => Perm (Fin i)) (fun z => f (z ⟨n, h⟩)) (fun p => f p.1) fun _ => rfl, ← univ_product_univ, expect_product]; simp

instance : orders.IsMean := ⟨(orders_apply (n := 0) fun _ => 1).trans (by simp)⟩

theorem expect_perm {n} (f : Fin n → ℝ) (r r') : 𝔼 π : Perm (Fin n), f (π r) = 𝔼 π : Perm (Fin n), f (π r') :=
  Fintype.expect_equiv (.mulRight (Equiv.swap r r')) _ _ (by simp)

def first {a : Axis} (m : ℝ) (σ : Perm a) : Fin (min a.n ⌊m / a.ε⌋₊) ↪ a := (Fin.castLEEmb (min_le_left ..)).trans σ.toEmbedding

end Frames
open Frames

@[reducible] def Grid.shuffle (m : ℝ) (C : Grid K P Ω) : Grid K P (Orders × Orders × Ω) :=
  ⟨_, _, C.sites, C.countable, C.μ, C.pos, fun ω => (C.cone ω.2.2).select (first m (ω.1 _)) (ω.2.1 C.γ.n).toEmbedding,
    fun ω r c => C.pt ω.2.2 (first m (ω.1 _) r) (ω.2.1 _ c)⟩

theorem Grid.van_shuffle (m) (C : Grid K P Ω) (A ω s t Θ) :
    (C.shuffle m).van A ω s t Θ = C.van A ω.2.2 (s.map (first m (ω.1 _))) (t.map (ω.2.1 C.γ.n).toEmbedding) Θ := by
  simp only [van, Cone.van, inf_map]; rfl

theorem Grid.len_shuffle (m) (C : Grid K P Ω) : (C.shuffle m).len = C.len := rfl

theorem Grid.row_shuffle (m) (C : Grid K P Ω) (A ω r Θ) : (C.shuffle m).van A ω {r} univ Θ = C.van A ω.2.2 {first m (ω.1 _) r} univ Θ := by
  rw [van_shuffle, map_singleton]; exact congrArg (C.van _ _ _ · _) (map_univ_equiv _)

namespace Grids
variable (G : Grids K w)

theorem eventually_shuffle {p : _ → Prop} (h : ∀ᶠ C in G.filter, ∀ m, p (C.shuffle m)) : ∀ᶠ C in atTop.bind fun m => G.filter.map (Grid.shuffle m), p C :=
  eventually_bind.2 (.of_forall fun m => h.mono fun _ h => h m)

theorem mean_shuffle {n n'} (f : Perm (Fin n) → Perm (Fin n') → G.Ω → ℝ) :
    (orders.prod (orders.prod G.mean) fun ω => f (ω.1 n) (ω.2.1 n') ω.2.2) = 𝔼 σ, 𝔼 π, G.mean (f σ π) :=
  (orders_apply fun σ => orders fun π => G.mean (f σ (π n'))).trans (expect_congr rfl fun σ _ => orders_apply fun π => G.mean (f σ π))

theorem shuffle_le {n n'} (f : Perm (Fin n) → Perm (Fin n') → G.Ω → ℝ) (h : ∀ σ π, G.mean (f σ π) ≤ a) :
    (orders.prod (orders.prod G.mean) fun ω => f (ω.1 n) (ω.2.1 n') ω.2.2) ≤ a :=
  (G.mean_shuffle f).trans_le (expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => h ..)

@[reducible] def shuffle : Grids K w where
  Ω := _
  mean := orders.prod (orders.prod G.mean)
  filter := atTop.bind fun m => G.filter.map (Grid.shuffle m)
  neBot := (frequently_true_iff_neBot _).1 (frequently_bind.2 (.of_forall fun _ => .of_forall fun _ => trivial))
  law := G.eventually_shuffle <| G.law.mono fun C h m r c f b => by simp [Weight.prod_apply, h _ _ f b]
  off c := G.eventually_shuffle ((G.off c).mono fun _ h _ => h)
  fine p := G.eventually_shuffle ((G.fine p).mono fun _ h _ => h)
  long M := eventually_bind.2 <| (eventually_ge_atTop (M + 1)).mono fun m l => ((G.long M).and (G.fine one_pos)).mono fun C ⟨⟨a, b⟩, e, _⟩ => by
    refine ⟨?_, b⟩
    simp only [Axis.mass, card_univ, Fintype.card_fin, Nat.cast_min, min_mul_of_nonneg _ _ C.ρ.pos.le] at a ⊢
    exact le_min a (by linarith [(div_lt_iff₀ C.ρ.pos).1 (Nat.lt_floor_add_one (m / C.ρ.ε))])

theorem alike_shuffle : G.shuffle.Alike := G.eventually_shuffle <| .of_forall fun C m r r' F => by
  let f (r) (π : Perm C.γ) (ω) := F (fun c => (C.cone ω).ker r (π c)) fun c => C.pt ω r (π c)
  exact (G.mean_shuffle fun σ => f (first m σ r)).trans ((expect_perm (fun r => 𝔼 π, G.mean (f r π)) ..).trans (G.mean_shuffle fun σ => f (first m σ r')).symm)

theorem alike_swap_shuffle : G.shuffle.swap.Alike := eventually_map.2 <| G.eventually_shuffle <| .of_forall fun C m c c' F => by
  let f (σ : Perm C.ρ) (c ω) := F (fun r => (C.cone ω).ker (first m σ r) c) fun r => C.pt ω (first m σ r) c
  exact (G.mean_shuffle fun σ π => f σ (π c)).trans
    ((expect_congr rfl fun σ _ => expect_perm (fun c => G.mean (f σ c)) ..).trans (G.mean_shuffle fun σ π => f σ (π c')).symm)

variable {G}

theorem RowBound.shuffle (h : G.RowBound X b) : G.shuffle.RowBound X b := fun Θ p η q => G.eventually_shuffle <| (h Θ p η q).mono fun C h m r => by
  unfold Grid.rowLen; rw [Weight.congr _ fun ω => congrArg ((C.shuffle m).len (lat X.source)) (C.row_shuffle m X.kernel ω r Θ)]
  exact G.shuffle_le (n' := 0) (fun σ _ => C.rowLen X.kernel (lat X.source) Θ (first m σ r)) fun σ _ => h (first m σ r)

theorem Fills.shuffle (h : G.Fills X a b η) : G.shuffle.Fills X a b η := G.eventually_shuffle <| Eventually.mono h fun C h m s t x y => by
  simp only [Grid.van_shuffle]
  refine le_of_le_of_eq ?_ (G.mean_shuffle fun σ π ω => len _ (C.van _ ω (s.map (first m σ)) (t.map π.toEmbedding) 1)).symm
  refine le_expect univ_nonempty fun σ _ => le_expect univ_nonempty fun π _ => ?_
  simpa only [card_map] using h (s.map (first m σ)) (t.map π.toEmbedding) (by simpa using x) (by simpa using y)

omit [Tensor K] [ValuedField K] in
theorem _root_.RankTwoForms.Component.Frames.pi_reindex {α β : Type} [Finite α] [Finite β] (e : α ≃ β) (E : β → K.Sub Unit) :
    (Lin.Sub.pi fun a => E (e a)).reindex (e.prodCongr (.refl Unit)) = .pi E := by
  ext x; simp [e.surjective.forall, Function.comp_def]

theorem _root_.RankTwoForms.Component.Frames.rankModulo_leadValues_map {α β : Type} [Finite α] [Finite β] (e : α ↪ β) (s : Finset α) (τ) (E : β → K.Sub Unit) (B : β → K.Res.Sub Unit) :
    exc ⊤ (leadValues τ (fun c : s => E (e c)) ⊔ .pi fun c : s => B (e c)) = exc ⊤ (leadValues τ (fun c : s.map e => E c) ⊔ .pi fun c : s.map e => B c) := by
  let i := equivMap e s
  have : (ball 0 : K.Mod Unit).map (.pull Prod.snd) = ((ball 0 : K.Mod Unit).map (.pull Prod.snd)).reindex (i.prodCongr (.refl Unit)) := by
    ext x; simp only [Lin.Sub.mem_map, mem_reindex]; simp [funext_iff, i.surjective.forall, -Subtype.forall]
  rw [leadValues, leadValues, ← pi_reindex i, ← pi_reindex i, this, ← excess_reindex _ _ (i.prodCongr (.refl Unit))]
  have sup {L : Lin} (X Y : L.Sub (s × Unit)) : (X ⊔ Y).reindex (i.prodCongr (.refl _)) = X.reindex (i.prodCongr (.refl _)) ⊔ Y.reindex (i.prodCongr (.refl _)) := by
    simp only [reindex_eq_map, Lin.Sub.map_sup]
  simp only [Lax.map_reindex, ← sup, lead_reindex]; simp [i]

theorem FillsRow.shuffle {τ} (h : G.FillsRow X a τ η) : G.shuffle.FillsRow X a τ η := fun B _ e => G.eventually_shuffle <| (h B e).mono fun C h m r s l => by
  simp only [← Weight.const_mul] at h ⊢
  refine G.shuffle_le (fun σ π ω => _ * exc ⊤ (leadValues τ (fun c : s => (C.cone ω).ker (first m σ r) (π c)) ⊔
    .pi fun c : s => red (B (C.pt ω (first m σ r) (π c))))) fun σ π => ?_
  exact (G.mean.congr fun ω => congrArg _ (rankModulo_leadValues_map π.toEmbedding s τ _ fun c => red (B (C.pt ω _ c)))).trans_le (h _ _ (by simpa using l))

theorem FillsRow.swap_shuffle {τ} (h : G.swap.FillsRow X a τ η) : G.shuffle.swap.FillsRow X a τ η :=
  fun B _ e => eventually_map.2 <| G.eventually_shuffle <| (eventually_map.1 (h B e)).mono fun C h m c s l => by
  simp only [← Weight.const_mul] at h ⊢
  refine G.shuffle_le (fun σ π ω => _ * exc ⊤ (leadValues τ (fun r : s => (C.cone ω).ker (first m σ r) (π c)) ⊔
    .pi fun r : s => red (B (C.pt ω (first m σ r) (π c))))) fun σ π => ?_
  exact (G.mean.congr fun ω => congrArg _ (rankModulo_leadValues_map (first m σ) s τ ((C.cone ω).ker · _) fun r => red (B (C.pt ω r _)))).trans_le
    (h (π c) _ (by simpa using l))

theorem columns_shuffle (h : ∀ 𝒩 : Nets K w, 𝒩.IsLimit G → 𝒩.swap.Deg X (a * w X.rank)) : G.shuffle.swap.RowBound X a := fun Θ p η q =>
  eventually_map.2 <| eventually_bind.2 <| (eventually_ge_atTop 0).mono fun m m0 => eventually_map.2 <| by
  by_contra n
  let G' : Grids K w := { G with
    filter := _, neBot := frequently_iff_neBot.1 (not_eventually.1 n), law := G.law.filter_mono inf_le_left, off := fun c => (G.off c).filter_mono inf_le_left
    fine := fun p => (G.fine p).filter_mono inf_le_left, long := fun M => (G.long M).filter_mono inf_le_left }
  obtain ⟨𝒩, u, i, l, e⟩ := Nets.exists_isLimit G'
  have h := h 𝒩 ⟨u, i, l.trans inf_le_left, e⟩ Θ p m m0
  let f (C : Grid K P G.Ω) (c σ ω) := C.swap.len (lat X.source) (C.swap.van X.kernel ω {c} (seg σ 0 m) Θ)
  have b := G.mean.bdd_apply (f := fun (C : Grid K P G.Ω) ω => 𝔼 p : C.γ × Perm C.ρ, (net C.swap ω).rowLen X.kernel (lat X.source) (ball Θ) p.1 (seg p.2 0 m))
    ((bdd_expect (f := fun x p => Row.len X.kernel (lat X.source) (ball Θ) 0 m ⟨x, p⟩) (Row.bdd_len' (by within))).comp fun y : Grid K P G.Ω × G.Ω => net y.1.swap y.2)
  rw [Nets.len_lat, Nets.len, Nets.line, pick_apply, Nets.swap, Weight.map_apply, e, span_lat, ← Samp.mean_rank] at h
  refine absurd ((u.mono_ae (f := fun _ => w X.rank * (Θ ^ 2 / 2 + a * Θ) + η) (l (mem_inf_of_right ?_)) (.const _) b).trans h) (by simp; linarith)
  intro C k
  obtain ⟨c, k⟩ := not_forall.1 k
  have : Nonempty C.γ := ⟨c⟩
  have s (σ : Perm C.ρ) : univ.map (first m σ) = seg σ 0 m := by
    rw [first, ← Finset.map_map, seg]; congr 1; ext i
    simpa using ⟨fun ⟨j, e⟩ => e ▸ (lt_min_iff.1 j.2).2, fun h => ⟨⟨i, lt_min i.2 h⟩, rfl⟩⟩
  refine (not_le.1 k).le.trans_eq (Eq.trans ?_ ((G.mean_shuffle fun σ π => f C (π c) σ).trans ?_))
  · refine Weight.congr _ fun ω => congrArg (C.swap.len _) ?_
    simp only [← s, Grid.van, Cone.van, inf_map, inf_singleton]; rfl
  · simp only [rowLen_net, Nets.mean_expect]
    rw [← univ_product_univ, expect_product, expect_comm univ (univ (α := Perm C.ρ))]
    refine expect_congr rfl fun σ _ => ?_
    rw [← Fintype.expect_const (ι := C.γ) (𝔼 π : Perm C.γ, _), expect_congr rfl fun c' _ => expect_perm (fun c => G.mean (f C c σ)) c c', expect_comm,
      expect_congr rfl fun (π : Perm C.γ) _ => Fintype.expect_equiv π _ (fun c => G.mean (f C c σ)) fun _ => rfl, Fintype.expect_const]

namespace Gauss
variable (Γ : G.Gauss g) (φ : G.Ω → P → P) (h : ∀ᶠ C in G.filter, ∀ ω r c, φ ω (C.pt ω r c) = Γ.pt C ω r)

def shuffle [Nonempty P] : G.shuffle.Gauss g where
  pt C ω r := if p : 0 < C.γ.n then φ ω.2.2 (C.pt ω r ⟨0, p⟩) else Classical.ofNonempty
  law := G.eventually_shuffle <| by
    filter_upwards [h, Γ.law, Nets.eventually_nonempty G] with C h l ⟨_, ⟨c⟩⟩ m r f b
    simp [c.pos, h, l _ f b]

variable {Γ} in
theorem Sees.shuffle [Nonempty P] (s : Γ.Sees X b) : (Γ.shuffle φ h).Sees X b := fun k k0 Θ p η q Y y => G.eventually_shuffle <| by
  filter_upwards [h, s k k0 Θ p η q Y y, Nets.eventually_nonempty G] with C e l ⟨_, ⟨c⟩⟩ m r
  rw [Weight.congr _ fun ω => congrArg (fun V => |(C.shuffle m).len Y (twist k (lat X.source) ⊔ V) -
    Θ * len Y (twist k (lat X.source) ⊔ sub (X.kernel ((Γ.shuffle φ h).pt (C.shuffle m) ω r)))|) (C.row_shuffle m X.kernel ω r Θ)]
  simp only [Grid.len_shuffle, Gauss.shuffle, c.pos, dite_true, e]
  exact G.shuffle_le (n' := 0) (fun σ _ ω => |C.len Y (twist k (lat X.source) ⊔ C.van X.kernel ω {first m σ r} univ Θ) -
    Θ * len Y (twist k (lat X.source) ⊔ sub (X.kernel (Γ.pt C ω (first m σ r))))|) fun σ _ => l (first m σ r)

end Gauss
end Grids
end RankTwoForms.Component
