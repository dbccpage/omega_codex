import Gln.GaussianModel.RankTwo.Leaf.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets
import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ] [Finite α] {A A' : Pt → F.Sub ι} {B : Pt → F.Sub κ} {T : Pt → F.Sub Unit}
  {b b' c ε η : ℝ} {v : ℕ} {x : Qbar}

theorem eventually_generic {p : Pt → Prop} : (∀ᶠ z in generic, p z) ↔ ∀ᶠ x in cofinite, ∀ θ, p (θ, x) := by
  rw [generic, eventually_comap]
  exact eventually_congr (.of_forall fun _ => ⟨fun h θ => h _ rfl, fun h _ e => by subst e; exact h _⟩)

theorem eventually_generic_iff {p : Pt → Prop} : (∀ᶠ z in generic, p z) ↔ ∃ Z : Finset Qbar, ∀ x ∉ Z, ∀ θ, p (θ, x) :=
  eventually_generic.trans ⟨fun h => ⟨(eventually_cofinite.1 h).toFinset, by simp⟩, fun ⟨Z, h⟩ => Z.eventually_cofinite_notMem.mono h⟩

theorem tendsto_mk (θ : Angle) : Tendsto (fun x => (θ, x)) cofinite generic := tendsto_comap_iff.2 tendsto_id

theorem tendsto_affine {k : FldInt} (w : Pt) (h : k ≠ 0) : Tendsto (fun z => dilate k z + w) generic generic :=
  tendsto_comap_iff.2 ((Function.Injective.tendsto_cofinite (f := fun x : Qbar => intEmb k * x + w.2) fun _ _ e => by simpa [show intEmb k ≠ 0 by simpa [intEmb]] using e).comp tendsto_comap)

theorem tendsto_add (w : Pt) : Tendsto (· + w) generic generic := by simpa using tendsto_affine w one_ne_zero

variable (F) in
structure Graded where
  Size {ι : Type} [Finite ι] : ℝ → (Pt → F.Sub ι) → Prop
  const {ι : Type} [Finite ι] (X : F.Sub ι) : Size 0 fun _ => X
  inf {ι : Type} [Finite ι] {b b'} {A B : Pt → F.Sub ι} : Size b A → Size b' B → Size (b + b') fun z => A z ⊓ B z
  map {ι κ : Type} [Finite ι] [Finite κ] {b} {A : Pt → F.Sub ι} (f : Mat ι κ) : Size b A → Size b fun z => (A z).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] {b} {A : Pt → F.Sub ι} (f : Mat κ ι) : Size b A → Size b fun z => (A z).comap f

namespace Graded
variable (G : Graded F)

theorem prod (h : G.Size b A) (k : G.Size b' B) : G.Size (b + b') fun z => (A z).prod (B z) := G.inf (G.comap _ h) (G.comap _ k)
theorem sup (h : G.Size b A) (k : G.Size b' A') : G.Size (b + b') fun z => A z ⊔ A' z := by simpa only [Lin.Sub.sup_eq_map] using G.map _ (G.prod h k)
theorem inf_const (h : G.Size b A) (X) : G.Size b fun z => A z ⊓ X := by simpa using G.inf h (G.const X)
theorem sup_const (h : G.Size b A) (X) : G.Size b fun z => A z ⊔ X := by simpa using G.sup h (G.const X)

theorem finsetInf {s : Finset β} {b : β → ℝ} {A : β → Pt → F.Sub ι} (h : ∀ a ∈ s, G.Size (b a) (A a)) : G.Size (∑ a ∈ s, b a) fun z => s.inf (A · z) := by
  induction s using Finset.cons_induction with
  | empty => exact G.const _
  | cons a s n ih => rw [forall_mem_cons] at h; simpa using G.inf h.1 (ih h.2)

theorem finsetSup {s : Finset β} {b : β → ℝ} {A : β → Pt → F.Sub ι} (h : ∀ a ∈ s, G.Size (b a) (A a)) : G.Size (∑ a ∈ s, b a) fun z => s.sup (A · z) := by
  induction s using Finset.cons_induction with
  | empty => exact G.const _
  | cons a s n ih => rw [forall_mem_cons] at h; simpa using G.sup h.1 (ih h.2)

theorem inter {A : α → Pt → F.Sub ι} (h : ∀ a, G.Size b (A a)) : G.Size (Nat.card α * b) fun z => Lin.Sub.inter (A · z) := by
  let := Fintype.ofFinite α
  simpa [Lin.Sub.inter] using G.finsetInf (s := univ) fun a _ => h a

theorem left (h : G.Size b A) : G.Size (Nat.card κ * b) fun z => (A z).left κ := G.inter fun _ => G.comap _ h
theorem right (h : G.Size b A) : G.Size (Nat.card κ * b) fun z => (A z).right κ := G.inter fun _ => G.comap _ h
theorem pow (h : G.Size b T) : G.Size (Nat.card κ * b) fun z => (T z).pow κ := G.inter fun _ => G.comap _ h
theorem pack (Ψ : F.Sub (ι ⊕ κ)) (h : G.Size b A) : G.Size b fun z => GaussianFoundations.pack Ψ (A z) := zero_add b ▸ G.map _ (G.inf (G.const _) (G.comap _ h))
theorem unpack (Ψ : F.Sub (κ ⊕ ι)) (h : G.Size b A) : G.Size b fun z => GaussianFoundations.unpack Ψ (A z) := zero_add b ▸ G.map _ (G.inf (G.const _) (G.comap _ h))
theorem image (f : F.Map ι κ) (h : G.Size b A) : G.Size b fun z => f.image (A z) := by
  simpa [Lin.Map.image, relImage, inf_comm] using G.map .snd (G.inf_const (G.comap .fst h) f.graph)
theorem preimage (f : F.Map κ ι) (h : G.Size b A) : G.Size b fun z => f.preimage (A z) := by
  simpa [Lin.Map.preimage, relPreimage, inf_comm] using G.map .fst (G.inf_const (G.comap .snd h) f.graph)

end Graded

variable [Tensor F] {𝒜 : Line τ F} {𝓕 : Functions 𝒜}

namespace Functions

abbrev graded (𝓕 : Functions 𝒜) : Graded F := ⟨𝓕.Size, 𝓕.const, 𝓕.inf, 𝓕.map, 𝓕.comap⟩

theorem Size.fn (h : 𝓕.Size b A) : 𝓕.Fn A := ⟨b, h⟩
theorem Size.add (h : 𝓕.Size b A) (w : Pt) : 𝓕.Size b fun z => A (z + w) := by simpa using 𝓕.affine w one_ne_zero h

attribute [fun_prop] Fn

namespace Fn

@[fun_prop] theorem const (X : F.Sub ι) : 𝓕.Fn fun _ => X := ⟨_, 𝓕.const X⟩
@[fun_prop] theorem inf : 𝓕.Fn A → 𝓕.Fn A' → 𝓕.Fn fun z => A z ⊓ A' z | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, 𝓕.inf h k⟩
@[fun_prop] theorem sup : 𝓕.Fn A → 𝓕.Fn A' → 𝓕.Fn fun z => A z ⊔ A' z | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, 𝓕.graded.sup h k⟩
@[fun_prop] theorem prod : 𝓕.Fn A → 𝓕.Fn B → 𝓕.Fn fun z => (A z).prod (B z) | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, 𝓕.graded.prod h k⟩
@[fun_prop] theorem map (f : Mat ι κ) : 𝓕.Fn A → 𝓕.Fn fun z => (A z).map f | ⟨_, h⟩ => ⟨_, 𝓕.map f h⟩
@[fun_prop] theorem comap (f : Mat κ ι) : 𝓕.Fn A → 𝓕.Fn fun z => (A z).comap f | ⟨_, h⟩ => ⟨_, 𝓕.comap f h⟩
@[fun_prop] theorem reindex (e : ι ≃ κ) (h : 𝓕.Fn A) : 𝓕.Fn fun z => (A z).reindex e := h.comap _
@[fun_prop] protected theorem perm (g) : 𝓕.Fn A → 𝓕.Fn fun z => GaussianFoundations.perm g (A z) | ⟨_, h⟩ => ⟨_, 𝓕.perm g h⟩
@[fun_prop] theorem left : 𝓕.Fn A → 𝓕.Fn fun z => (A z).left κ | ⟨_, h⟩ => ⟨_, 𝓕.graded.left h⟩
@[fun_prop] theorem right : 𝓕.Fn A → 𝓕.Fn fun z => (A z).right κ | ⟨_, h⟩ => ⟨_, 𝓕.graded.right h⟩
@[fun_prop] theorem pow : 𝓕.Fn T → 𝓕.Fn fun z => (T z).pow κ | ⟨_, h⟩ => ⟨_, 𝓕.graded.pow h⟩
@[fun_prop] theorem tens (h : 𝓕.Fn A) (k : 𝓕.Fn B) : 𝓕.Fn fun z => (A z).tens (B z) := h.left.inf k.right
@[fun_prop] theorem pack {Ψ : Pt → F.Sub (ι ⊕ κ)} (k : 𝓕.Fn Ψ) (h : 𝓕.Fn A) : 𝓕.Fn fun z => GaussianFoundations.pack (Ψ z) (A z) := (k.inf (h.comap _)).map _
@[fun_prop] theorem unpack {Ψ : Pt → F.Sub (κ ⊕ ι)} (k : 𝓕.Fn Ψ) (h : 𝓕.Fn A) : 𝓕.Fn fun z => GaussianFoundations.unpack (Ψ z) (A z) := (k.inf (h.comap _)).map _
@[fun_prop] theorem image (f : F.Map ι κ) : 𝓕.Fn A → 𝓕.Fn fun z => f.image (A z) | ⟨_, h⟩ => ⟨_, 𝓕.graded.image f h⟩
@[fun_prop] theorem preimage (f : F.Map κ ι) : 𝓕.Fn A → 𝓕.Fn fun z => f.preimage (A z) | ⟨_, h⟩ => ⟨_, 𝓕.graded.preimage f h⟩
theorem affine {k : FldInt} (w : Pt) (n : k ≠ 0) : 𝓕.Fn A → 𝓕.Fn fun z => A (dilate k z + w) | ⟨_, h⟩ => ⟨_, 𝓕.affine w n h⟩
theorem add (w : Pt) : 𝓕.Fn A → 𝓕.Fn fun z => A (z + w) | ⟨_, h⟩ => ⟨_, h.add w⟩
theorem zeros (v) (h : 0 < ε) : 𝓕.Fn fun z => 𝒜.zeros v z.2 ε := 𝓕.poly v h

@[fun_prop] theorem finsetInf {s : Finset β} {A : Pt → β → F.Sub ι} (h : ∀ a, 𝓕.Fn (A · a)) : 𝓕.Fn fun z => s.inf (A z) :=
  ⟨_, 𝓕.graded.finsetInf fun a _ => (h a).choose_spec⟩
@[fun_prop] theorem finsetSup {s : Finset β} {A : Pt → β → F.Sub ι} (h : ∀ a, 𝓕.Fn (A · a)) : 𝓕.Fn fun z => s.sup (A z) :=
  ⟨_, 𝓕.graded.finsetSup fun a _ => (h a).choose_spec⟩
@[fun_prop] theorem inter {A : Pt → α → F.Sub ι} (h : ∀ a, 𝓕.Fn (A · a)) : 𝓕.Fn fun z => Lin.Sub.inter (A z) := finsetInf h
@[fun_prop] theorem pi {A : Pt → α → F.Sub ι} (h : ∀ a, 𝓕.Fn (A · a)) : 𝓕.Fn fun z => Lin.Sub.pi (A z) := inter fun a => (h a).comap _

theorem hasLim : 𝓕.Fn A → HasLim A | ⟨_, h⟩ => 𝓕.hasLim h
theorem exists_on (h : 𝓕.Fn A) : ∃ S : Set Site, S.Countable ∧ ∀ z, On S (A z) := h.hasLim.out

theorem exists_off (h : 𝓕.Fn A) {S : Set Site} (c : S.Countable) : ∃ g, ∀ z, On Sᶜ (GaussianFoundations.perm g (A z)) :=
  let ⟨_, c', o⟩ := h.exists_on; let ⟨g, d⟩ := Site.exists_disjoint c' c; ⟨g, fun z => On.compl (On.image (o z) g) d⟩

theorem tendsto : 𝓕.Fn A → Tendsto (fun z => rk (A z)) generic (𝓝 (rank A)) | ⟨_, h⟩ => 𝓕.tendsto_rank h

theorem tendsto_excess₂ (h : 𝓕.Fn A) (k : 𝓕.Fn A') : Tendsto (fun z => exc (A z) (A' z)) generic (𝓝 ((rank fun z => A z ⊔ A' z) - rank A')) :=
  (h.sup k).tendsto.sub k.tendsto

theorem tendsto_dist (h : 𝓕.Fn A) (k : 𝓕.Fn A') :
    Tendsto (fun z => dist (A z) (A' z)) generic (𝓝 ((rank fun z => A z ⊔ A' z) - rank fun z => A z ⊓ A' z)) := by
  simpa only [dist_eq_rk] using (h.sup k).tendsto.sub (h.inf k).tendsto

theorem near (h : 𝓕.Fn A) (p : 0 < η) : ∀ᶠ z in generic, |rk (A z) - rank A| ≤ η := h.tendsto (Metric.closedBall_mem_nhds _ p)
theorem rank_le (h : 𝓕.Fn A) (l : ∀ᶠ z in generic, rk (A z) ≤ c) : rank A ≤ c := le_of_tendsto h.tendsto l
theorem le_rank (h : 𝓕.Fn A) (l : ∀ᶠ z in generic, c ≤ rk (A z)) : c ≤ rank A := ge_of_tendsto h.tendsto l
theorem rank_nonneg (h : 𝓕.Fn A) : 0 ≤ rank A := h.le_rank (by simp)
theorem rank_le_card (h : 𝓕.Fn A) : rank A ≤ Nat.card ι := h.rank_le (.of_forall fun _ => rk_le_card _)
theorem corank_nonneg (h : 𝓕.Fn T) : 0 ≤ corank T := by simpa [corank] using h.rank_le_card
theorem corank_le_one (h : 𝓕.Fn T) : corank T ≤ 1 := sub_le_self _ h.rank_nonneg
theorem rank_mono (h : 𝓕.Fn A) (k : 𝓕.Fn A') (l : ∀ z, A z ≤ A' z) : rank A ≤ rank A' := le_of_tendsto_of_tendsto' h.tendsto k.tendsto fun z => rk_mono (l z)
theorem rank_affine (h : 𝓕.Fn A) {k : FldInt} (w : Pt) (n : k ≠ 0) : (rank fun z => A (dilate k z + w)) = rank A := (h.tendsto.comp (tendsto_affine w n)).limUnder_eq
theorem rank_add (h : 𝓕.Fn A) (w : Pt) : (rank fun z => A (z + w)) = rank A := (h.tendsto.comp (tendsto_add w)).limUnder_eq

theorem abs_rank_sub_le (h : 𝓕.Fn A) (k : 𝓕.Fn A') (l : ∀ᶠ z in generic, dist (A z) (A' z) ≤ c) : |rank A - rank A'| ≤ c :=
  le_of_tendsto (h.tendsto.sub k.tendsto).abs (l.mono fun _ => (abs_rk_sub_le _ _).trans)

theorem corank_sup {T'} (h : 𝓕.Fn T) (k : 𝓕.Fn T') (i : ∀ z, Indep (T z) (T' z)) : (corank fun z => T z ⊔ T' z) = corank T * corank T' :=
  tendsto_nhds_unique ((h.sup k).tendsto.const_sub 1) (by simpa [(i _).rk_sup, corank] using (h.tendsto.const_sub 1).mul (k.tendsto.const_sub 1))

end Fn
end Functions

@[simp] theorem rank_const (X : F.Sub ι) : (rank fun _ => X) = rk X := tendsto_const_nhds.limUnder_eq
@[simp] theorem rank_perm (g) : (rank fun z => perm g (A z)) = rank A := by simp [rank]
@[simp] theorem corank_perm (g) : (corank fun z => perm g (T z)) = corank T := by simp [corank]

namespace Polys
variable (P : Polys τ F)

theorem on_oper {S} (h : IsOper Adm S) : (On P.sites).HasMap (P.oper ι κ S) := P.hasMap_op _ _ fun _ _ => P.on (h.block.part ..)
theorem on_jet : (On P.sites).HasMap (P.jet κ x ε) := P.on_oper (.jet (.adm x) _)
theorem on_polys : On P.sites (P.polys κ c) := P.on_jet.image (Class.top _)
theorem on_kernel : On P.sites (P.kernel κ c x ε) := Class.inf _ P.on_polys (P.on_jet.preimage (Class.bot _))
theorem stable {X : F.Sub ι} (h : On P.sitesᶜ X) : P.Stable X := fun _ e _ => mem_of_rk_tens (Tensor.rk_tens (P.on e) h)
theorem kernel_eq_ker : P.kernel (Fin v) v x ε = (P.jet (Fin v) x ε).ker := by rw [Acts.kernel, P.polys_eq_top (by simp), top_inf_eq]

end Polys

namespace Line
variable (𝒜)

theorem on_zeros (v x ε) : On 𝒜.sites (𝒜.zeros v x ε) := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  rw [← e.on_iff, h.zeros, ← h.sites]; exact P.on_kernel

theorem on_polys (v c) : On 𝒜.sites (𝒜.polys v c) := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  rw [← e.on_iff, h.polys, ← h.sites]; exact P.on_polys

theorem on_mulBy (v v' x ε) : On 𝒜.sites (𝒜.mulBy v v' x ε).graph := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  rw [← e.on_iff, h.mulBy, ← h.sites]; exact P.on_oper (.mul (.root (.adm _)))

theorem rk_zeros (p : 0 ≤ ε) (l : ε ≤ v) : rk (𝒜.zeros v x ε) = v - ε := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  rw [← e.rk_eq, h.zeros, P.rk_kernel (.adm _) p l (by simp)]

theorem rk_polys (p : 0 ≤ c) (l : c ≤ v) : rk (𝒜.polys v c) = c := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  rw [← e.rk_eq, h.polys, P.rk_polys p (by simpa)]

@[gcongr] theorem polys_mono (l : b ≤ c) : 𝒜.polys v b ≤ 𝒜.polys v c := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  rw [← e.le_iff, h.polys, h.polys]; exact P.polys_mono l

@[simp] theorem polys_self : 𝒜.polys v v = ⊤ := eq_of_le_of_rk_le le_top (by simp [𝒜.rk_polys])
@[simp] theorem polys_zero : 𝒜.polys v 0 = ⊥ := rk_eq_zero.1 (𝒜.rk_polys le_rfl (by simp))

@[gcongr] theorem zeros_anti (l : b ≤ c) : 𝒜.zeros v x c ≤ 𝒜.zeros v x b := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  rw [← e.le_iff, h.zeros, h.zeros, P.kernel_eq_ker, P.kernel_eq_ker]
  intro y m
  rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m ⊢
  rw [← P.cut_jet (.adm _) l, m, map_zero]

theorem isCompl_zeros (p : 0 ≤ ε) (l : ε ≤ v) : IsCompl (𝒜.zeros v x ε) (𝒜.polys v ε) := by
  have z : 𝒜.zeros v x ε ⊓ 𝒜.polys v ε = ⊥ := by
    obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
    rw [← le_bot_iff, ← e.le_iff, Hom.map_inf, h.zeros, h.polys, P.kernel_eq_ker, Lax.map_bot]
    exact fun y m => mem_bot.2 (P.eq_zero_of_jets (s := {x}) (c := id) (ε := fun _ => ε) (by simp) (by simpa) (by simp) (by simpa using m.2) (by simpa using m.1))
  refine .of_eq z (eq_of_le_of_rk_le le_top ?_)
  have := rk_sup_add_inf (𝒜.zeros v x ε) (𝒜.polys v ε)
  simp_all [𝒜.rk_zeros, 𝒜.rk_polys, rk_bot]

theorem corank_inf_zeros (p : 0 ≤ ε) (s : Finset Qbar) (l : #s * ε ≤ v) : exc ⊤ (s.inf fun x => 𝒜.zeros v x ε) = #s * ε := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  have : e (s.inf fun x => 𝒜.zeros v x ε) = P.multiples (Fin v) v ((Width.N τ).equation s id fun _ => ε) := by
    ext y
    simp [h.zeros, P.kernel_eq_ker, Acts.multiples, P.polys_eq_top,
      P.rem_equation_eq_zero_iff (s := s) (c := id) (ε := fun _ => ε) (by simp) (fun _ _ => p) (by simp [Set.Pairwise])]
  rw [excess_of_ge₂ le_top, ← e.rk_eq (s.inf _), this, P.rk_multiples (.equation (by simp) fun _ _ => p) (by simpa) (by simp)]; simp

end Line
end RankTwoForms.Leaf
