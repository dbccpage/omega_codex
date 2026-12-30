import Gln.GaussianModel.Foundations.CurveSquare.Symmetry
import Gln.GaussianModel.Foundations.CurveSquare.Curve.DistantTranslates
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Maass Filter Finset

structure Setting (L : Lin) (Z : Flow) where
  (Const Alg : Class L)
  tr : Z → L.Sub Unit → L.Sub Unit

variable {L L' : Lin} [Tensor L] [Tensor L'] {Z : GaussianFoundations.Flow} (C : Setting L Z) (C' : Setting L' Z) {B N N' : L.Sub Unit} {ε H η : ℝ} {S Y : Set Site}

namespace Setting

def Tiles (N : L.Sub Unit) : Prop := C.Alg N ∧ ∃ (n : ℕ) (z : ℕ → Z), n * (1 - rk N) = 1 ∧ (range n).inf (fun i => C.tr (z i) N) = ⊥

structure Frame (B N' : L.Sub Unit) (ε H η : ℝ) where
  sites : Set Site
  (N Γ Δ : L.Sub Unit)
  T : ℕ → L.Sub Unit
  q : ℕ
  off : On sitesᶜ B ∧ On sitesᶜ N'
  on_N : On sites N
  on_T (j) : On sites (T j)
  tiles : C.Tiles N
  alg (j) : C.Alg (T j)
  const : C.Const Γ ∧ C.Const Δ
  mono : Monotone T
  top : T q = ⊤
  small : 1 - rk N ≤ η
  rk_le : rk (T 0) ≤ H * (1 - rk N)
  far : ∀ᶠ z in cocompact Z, C.tr z (T 0) ⊔ N = ⊤
  values : exc Γ (B ⊔ N) ≤ ε * (1 - rk N)
  leading : ∑ j ∈ range q, exc (B ⊓ T (j + 1)) (Γ ⊔ T j) ≤ ε * (1 - rk N)
  diagonal : Δ ≤ N ⊔ N'
  exc_le : exc (T 0) Δ ≤ (1 + ε) * (1 - rk N)

def Framed (B : L.Sub Unit) : Prop := ∀ ε > 0, ∃ N' H, C.Tiles N' ∧ ∀ η > 0, Nonempty (C.Frame B N' ε H η)

structure Respects {D : Class L} (φ : PartialRankEmbedding D L') (g : Equiv.Perm Site) (X : L.Sub Unit) : Prop where
  dom : D X
  on {S : Set Site} : On S X → On (g '' S) (φ X)
  const : C.Const X → C'.Const (φ X)
  alg : C.Alg X → C'.Alg (φ X) ∧ ∀ z, D (C.tr z X) ∧ φ (C.tr z X) = C'.tr z (φ X)

variable {C C'}

section
variable {D : Class L} {φ : PartialRankEmbedding D L'} {g : Equiv.Perm Site}

theorem Tiles.map (t : C.Tiles N) (r : C.Respects C' φ g N) : C'.Tiles (φ N) := by
  obtain ⟨a, n, z, e, b⟩ := t
  obtain ⟨a, h⟩ := r.alg a
  refine ⟨a, n, z, by rwa [φ.rk_eq r.dom], ?_⟩
  simp only [← (h _).2]; rw [← φ.map_finsetInf fun _ _ => (h _).1, b, φ.map_bot]

def Frame.parts (f : C.Frame B N' ε H η) : Set (L.Sub Unit) := {B, N', f.N, f.Γ, f.Δ} ∪ .range f.T

theorem Frame.countable (f : C.Frame B N' ε H η) : f.parts.Countable := (Set.toFinite _).countable.union (Set.countable_range _)

def Frame.map (f : C.Frame B N' ε H η) (r : ∀ X ∈ f.parts, C.Respects C' φ g X) {B₁ N₁} (e : φ B = B₁) (e' : φ N' = N₁) : C'.Frame B₁ N₁ ε H η :=
  have b := r B (by simp [parts]); have p := r N' (by simp [parts]); have n := r f.N (by simp [parts])
  have s := r f.Γ (by simp [parts]); have d := r f.Δ (by simp [parts]); have t j := r (f.T j) (by simp [parts])
  have := b.dom; have := p.dom; have := n.dom; have := s.dom; have := d.dom; have dom j := (t j).dom
  { sites := g '' f.sites, N := φ f.N, Γ := φ f.Γ, Δ := φ f.Δ, T j := φ (f.T j), q := f.q
    off := by rw [← e, ← e', ← Set.image_compl_eq g.bijective]; exact ⟨b.on f.off.1, p.on f.off.2⟩
    on_N := n.on f.on_N
    on_T j := (t j).on (f.on_T j)
    tiles := f.tiles.map n
    alg j := ((t j).alg (f.alg j)).1
    const := f.const.imp s.const d.const
    mono _ _ l := φ.mono (dom _) (dom _) (f.mono l)
    top := by simp [f.top]
    small := by simpa (disch := in_class) using f.small
    rk_le := by simpa (disch := in_class) using f.rk_le
    far := f.far.mono fun z h => by
      obtain ⟨u, v⟩ := ((t 0).alg (f.alg 0)).2 z
      rw [← v, ← φ.map_sup u n.dom, h, φ.map_top]
    values := by rw [← e, ← φ.map_sup b.dom n.dom, φ.exc_apply_apply s.dom (by in_class), φ.rk_eq n.dom]; exact f.values
    leading := by
      rw [φ.rk_eq n.dom]; refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) f.leading
      rw [← e, ← φ.map_inf b.dom (dom _), ← φ.map_sup s.dom (dom _), φ.exc_apply_apply (by in_class) (by in_class)]
    diagonal := by rw [← e', ← φ.map_sup n.dom p.dom]; exact φ.mono d.dom (by in_class) f.diagonal
    exc_le := by rw [φ.exc_apply_apply (dom 0) d.dom, φ.rk_eq n.dom]; exact f.exc_le }

end

theorem Framed.eventually {γ : Type*} {l : Filter γ} [CountableInterFilter l] {D : γ → Class L} {φ : ∀ c, PartialRankEmbedding (D c) L'} {g} (h : C.Framed B)
    (r : ∀ X, ∀ᶠ c in l, C.Respects C' (φ c) g X) : ∀ᶠ c in l, C'.Framed (φ c B) := by
  choose N' H t f using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  replace f (n) (m : ℕ) := (f n (1 / (m + 1)) (by positivity)).some
  filter_upwards [eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun m => (eventually_countable_ball (f n m).countable).2 fun X _ => r X]
    with c r ε pos
  obtain ⟨n, a⟩ := exists_nat_one_div_lt pos
  refine ⟨_, H n, (t n).map (r n 0 _ (by simp [Frame.parts])), fun η pos => ?_⟩
  obtain ⟨m, b⟩ := exists_nat_one_div_lt pos
  have k := (f n m).map (r n m) rfl rfl
  have := sub_nonneg.2 (rk_le_one k.N)
  exact ⟨{ k with small := k.small.trans b.le, values := by grw [k.values, a], leading := by grw [k.leading, a], exc_le := by grw [k.exc_le, a] }⟩

variable (C) in
def HasCurveCopies : Prop := ∀ g X, C.Respects C ((perm g).toPartialRankEmbedding ⊤) g X

theorem Framed.copy (c : C.HasCurveCopies) (h : C.Framed B) (g) : C.Framed (perm g B) :=
  h.eventually (l := 𝓟 {()}) (φ := fun _ => (perm g).toPartialRankEmbedding ⊤) (fun X => .of_forall fun _ => c g X) rfl

theorem Framed.exists_off (c : C.HasCurveCopies) (h : C.Framed B) (pos : 0 < ε) (cY : Y.Countable) (o : On S B) : ∃ N' H, C.Tiles N' ∧ On (S ∪ Yᶜ) N' ∧
    ∀ η > 0, ∃ f : C.Frame B N' ε H η, On Yᶜ f.N ∧ (∀ j, On Yᶜ (f.T j)) ∧ On (S ∪ Yᶜ) f.Γ ∧ On (S ∪ Yᶜ) f.Δ := by
  obtain ⟨N', H, t, f⟩ := h ε pos
  obtain ⟨g, fix, off⟩ := exists_perm_off (A := Y \ S) (cY.mono Set.sdiff_subset) (On.mono o (by sites)) N'
  replace off : On (S ∪ Yᶜ) (perm g N') := On.mono off (by sites)
  refine ⟨_, H, t.map (c g _), off, fun η pos => ?_⟩
  replace f : C.Frame B (perm g N') ε H η := (f η pos).some.map (fun _ _ => c g _) fix rfl
  obtain ⟨U, sub, cU, fix⟩ := (On (f.sitesᶜ ∩ (S ∪ Yᶜ))).prod (On.inter f.off.1 (On.inl o)) (On.inter f.off.2 off)
  choose T cT oT using fun X : L.Sub Unit => exists_on X
  obtain ⟨k, e, d⟩ := exists_perm_disjoint cU (f.countable.biUnion fun X _ => cT X) (cY.mono Set.sdiff_subset) Set.disjoint_sdiff_left
  replace fix := fix k e
  have a (X) (m : X ∈ f.parts) : On (U ∪ Yᶜ) (perm k X) :=
    On.mono (On.image (On.mono (oT X) (Set.subset_biUnion_of_mem m)) k) fun s m => by have := Set.disjoint_right.1 d m; clear * - this; grind
  have b (X) (m : X ∈ f.parts) (o : On f.sites X) : On Yᶜ (perm k X) := On.mono (On.inter (a X m) (On.image o k)) fun s ⟨h, t, m, q⟩ =>
    h.resolve_left fun u => (sub u).1 (k.injective (q.trans (e s u).symm) ▸ m)
  have le : U ∪ Yᶜ ⊆ S ∪ Yᶜ := Set.union_subset (sub.trans Set.inter_subset_right) Set.subset_union_right
  exact ⟨f.map (fun _ _ => c k _) (by simpa using congr(Lin.Sub.map .fst $fix)) (by simpa using congr(Lin.Sub.map .snd $fix)),
    b _ (by simp [Frame.parts]) f.on_N, fun j => b _ (by simp [Frame.parts]) (f.on_T j), On.mono (a _ (by simp [Frame.parts])) le,
    On.mono (a _ (by simp [Frame.parts])) le⟩

end Setting
end SteinbergForms.Descent.Transport
