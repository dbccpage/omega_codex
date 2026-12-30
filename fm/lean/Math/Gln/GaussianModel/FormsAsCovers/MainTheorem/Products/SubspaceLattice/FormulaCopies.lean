import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SkodaMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.LimitImageLength

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point} {E E' E'' : Stage F}
  {N A : E.Sub} {N' A' : E'.Sub} {I J : E.Part} {I' J' : E'.Part}

open Stage

theorem Stage.Endo.endo_excess_map_eq_comap {u : E.Endo e} (h : u.shift = F.deg e) (g I J) : exc (g + e) (u.map I) J = exc g I (u.comap J) :=
  tendsto_nhds_unique (l := large I ×ˢ large J) (tendsto_excess_large ((tendsto_image ..).comp tendsto_fst) tendsto_snd _) <|
    (tendsto_excess_large tendsto_fst ((tendsto_image ..).comp tendsto_snd) g).congr fun x => tendsto_nhds_unique (tendsto_excess₂ ..) <| by
      rw [Function.comp_apply, ← Endo.term_push, h, show F.deg g + F.deg e = F.deg (g + e) from funext fun n => (F.deg_add ..).symm]; exact tendsto_excess₂ ..

variable (F) in
def Frame.Monomial (e : Point) := {φ : ι → X.E F.n₀ // ∀ n p, X.val _ p (φ n) ≤ (F.deg e n).1 p}

def Stage.monomial (E : Stage F) : Option (F.Monomial e) → E.Scalar e
  | none => default
  | some φ => ⟨fun n => Lat.unit _ (φ.1 n), fun n => unit_mem _ (φ.2 n)⟩

theorem Family.Def.gap_monomial (h : E.plain.Def g I) (a : e .round = 0) (b : e .rest = 0) :
    gap (g + e) (Stage.span e I) (⨆ φ, (E.monomial (e := e) φ).endo.map I) = 0 := gap_eq_zero.2 ⟨h.sits_span fun _ p =>
  let ⟨κ, _, φ, l, k⟩ := F.mem_kept p a b
  ⟨κ, _, fun j => E.monomial (some ⟨(φ · j), (l · j)⟩), (k · _), fun _ => .of_le (le_iSup (fun φ => (E.monomial φ).endo.map I) _)⟩, .of_le (iSup_le fun _ => map_le_span ..)⟩

namespace Copy

variable (c : Copy E E')

def level (n : ι) : Rough.Copy (E'.unit n / E.unit n) (E.M n) (E'.M n) :=
  ⟨c.lim n, c.comp, fun u p q => by rw [div_mul_comm, ← c.rank u p q, div_mul_cancel₀ _ (E'.pos n).ne'], c.hom, c.app⟩

def ofLevels {w : ι → ℝ} (f : ∀ n, Rough.Copy (w n) (E.M n) (E'.M n)) (h : ∀ n, w n = E'.unit n / E.unit n) (k : ∀ n, (f n).Keeps F.n₀) : Copy E E' :=
  ⟨(f · |>.lim), (f _).comp, fun {n _ _ _ _ _ _} u p q => by rw [(f n).rank u p q, h n]; field_simp [(E'.pos n).ne'], fun p => k _ p, (f _).hom, (f _).app⟩

theorem takes_unit {n} {a b : Deg H} {φ : X.E F.n₀} (p : IsConvex a.1) (q : IsConvex b.1) (l : ∀ p, X.val _ p φ ≤ (b - a).1 p) :
    (c.level n).Takes a b (Model.Over.mul _ a b (Lat.unit _ φ).1).hom (Model.Over.mul _ a b (Lat.unit _ φ).1).hom :=
  ⟨p, q, c.scalar p q l, (c.scalar p q l).trans ((c.level n).corner_comm p q _)⟩

def refl (E : Stage F) : Copy E E := ⟨fun _ _ _ => .id _, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, id, fun _ _ _ _ => rfl⟩

def trans (c' : Copy E' E'') : Copy E E'' := ofLevels (fun n => (c.level n).trans (c'.level n)) (fun n => div_mul_div_cancel₀ (E'.pos n).ne')
  fun n _ _ _ p q l => (congrArg (c'.lim n _ _) (c.scalar p q l)).trans ((c'.takes_unit p q l).after p _)

def pow (m : Mult ι) : Copy (E.pow m) (E'.pow m) := ofLevels (fun n => (c.level n).pow _) (fun n => (mul_div_mul_left _ _ (m.pos n).ne').symm)
  fun _ _ _ _ p q l => ((c.takes_unit p q l).pow _).left

def endo (u : E.Endo e) : E'.Endo e := ⟨u.shift, u.near, fun n => c.hom (u.u n)⟩

structure Takes (u : E.Endo e) (u' : E'.Endo e) : Prop where
  shift : u'.shift = u.shift
  out {n : ι} {a b : Deg H} : IsConvex a.1 → IsConvex b.1 → a + u.shift n = b → (c.level n).Takes a b ((u.u n).app a b) ((u'.u n).app a b)

theorem takes_endo (u : E.Endo e) : c.Takes u (c.endo u) := ⟨rfl, (c.level _).takes_hom _⟩

theorem takes_zero {n} {a b : Deg H} (p : IsConvex a.1) (q : IsConvex b.1) : (c.level n).Takes a b 0 0 := by simpa using (c.level n).takes_lim p q 0

theorem takes_monomial (φ : Option (F.Monomial e)) : c.Takes (E.monomial φ).endo (E'.monomial φ).endo := ⟨rfl, fun {n a b} p q h => by
  have k : b - a = F.deg e n := sub_eq_of_eq_add' h.symm
  have zero (Y : X.Over) (g : Deg H) : Y.all.of g 0 = 0 := by simpa using of_add (F := Y.all) (g := g) (zero_mem _) (zero_mem _)
  cases φ with
  | none => convert c.takes_zero p q <;> simp [Scalar.endo, monomial, default, cen, zero]
  | some φ => simpa only [Model.Over.mul, k] using! c.takes_unit (n := n) p q (by rw [k]; exact φ.2 n)⟩

structure IsCorner (π : E'.Endo 0) : Prop where
  shift : π.shift = F.deg 0
  app {n : ι} {a : Deg H} : IsConvex a.1 → (π.u n).app a a = c.lim n a a .id

def corner : E'.Endo 0 := c.endo (Scalar.one E).endo

theorem isCorner : c.IsCorner c.corner := ⟨rfl, fun {n a} p => by
  have e : a + (Scalar.one E).endo.shift n = a := by simp [Scalar.endo]
  have := c.app ((Scalar.one E).endo.u n) p (e.symm ▸ p)
  rw [e] at this; exact this.trans (by simp [Scalar.endo, Scalar.one, cen, of_one])⟩

def Holds (g : Point) (N : E.Sub) (N' : E'.Sub) : Prop := ∀ e ⦃a⦄, F.Near (g + e) a → ∀ᶠ n in F.𝒰, (c.level n).Holds (a n) ((N n).1 _) ((N' n).1 _)

def Tracks (g : Point) (I : E.Part) (I' : E'.Part) : Prop := ∃ᶠ x in large I ×ˢ large I', c.Holds g x.1 x.2

variable {c} {u : E.Endo e} {u' : E'.Endo e} {π : E'.Endo 0}

theorem Takes.pow (t : c.Takes u u') (m) : (c.pow m).Takes (u.pow m) (u'.pow m) :=
  ⟨t.shift, fun p q e => let k := (t.out p q e).pow (Fin (m.q _)); ⟨p, q, k.left, k.right⟩⟩

theorem IsCorner.pow (h : c.IsCorner π) (m) : (c.pow m).IsCorner (π.pow m) :=
  ⟨h.shift, fun p => LinearMap.ext fun v => funext fun i => congr($(h.app p) (v i)).trans (Rough.Copy.pow_corner (f := c.level _) v i).symm⟩

theorem IsCorner.push (h : c.IsCorner π) {n} {a : Deg H} (p : IsConvex a.1) (N') : (π.push N' n).1 a = ((N' n).1 a).map (c.lim n a a .id) :=
  h.app p ▸ Shifted.map_apply _ (by simp [h.shift]) _

namespace Holds

theorem add (h : c.Holds g N N') (e) : c.Holds (g + e) N N' := fun t _ n => h _ (add_assoc g e t ▸ n)

theorem top (p : g.Pos) : c.Holds g ⊤ ⊤ := fun e _ n => (n.above (p.add e)).isConvex.mono fun _ => .top

theorem bot (p : g.Pos) : c.Holds g ⊥ ⊥ := fun e _ n => (n.above (p.add e)).isConvex.mono fun _ => .bot

theorem sup (h : c.Holds g N N') (k : c.Holds g A A') : c.Holds g (N ⊔ A) (N' ⊔ A') := fun e _ n => ((h e n).and (k e n)).mono fun _ x => x.1.sup x.2

theorem inf (h : c.Holds g N N') (k : c.Holds g A A') : c.Holds g (N ⊓ A) (N' ⊓ A') := fun e _ n => ((h e n).and (k e n)).mono fun _ x => x.1.inf x.2

theorem push (h : c.Holds g N N') (t : c.Takes u u') : c.Holds (g + e) (u.push N) (u'.push N') := fun x a near => by
  filter_upwards [h x (a := a - u.shift) (near.add u.near.neg).congr, h.add e x near] with n k l
  have e : (a - u.shift) n + u.shift n = a n := sub_add_cancel ..
  rw [Endo.push, Endo.push, Shifted.map_apply _ e, (u'.u n).map_apply ((congrArg (_ + ·) (congrFun t.shift n)).trans e)]; exact k.map (t.out k.1 l.1 e)

theorem pull (h : c.Holds (g + e) N N') (t : c.Takes u u') (p : g.Pos) : c.Holds g (u.pull N) (u'.pull N') := fun x a near => by
  filter_upwards [h x (add_right_comm g x e ▸ near.near_add u.near), (near.above (p.add x)).isConvex] with n k l
  rw [Endo.pull.eq_1 u', Shifted.comap_apply _ (congrArg (a n + ·) (congrFun t.shift n))]; exact k.comap (t.out l k.1 rfl)

theorem solve {α β : Type} [Fintype α] [Fintype β] {s : ∀ n, System α β (E.M n)} {u' : ∀ n j i, Shifted (E'.M n) ((s n).b j - (s n).a i)} {𝒟 : Family E} {a b i₀}
    {N : α → E.Sub} {A : β → E.Sub} {N' A'} (y : 𝒟.IsSystem s a b i₀) (h : ∀ i, c.Holds (g + a i) (N i) (N' i)) (k : ∀ j, c.Holds (g + b j) (A j) (A' j))
    (t : ∀ j i {n} {a b : Deg H}, IsConvex a.1 → IsConvex b.1 → a + ((s n).b j - (s n).a i) = b → (c.level n).Takes a b (((s n).u j i).app a b) ((u' n j i).app a b)) :
    c.Holds g (Sub.solve s N A i₀) (Sub.solve (fun n => ⟨(s n).a, (s n).b, u' n⟩) N' A' i₀) := fun e _ near =>
  ((eventually_all.2 fun i => h i e (add_right_comm g e _ ▸ near.near_add (y.left i).2)).and
    (eventually_all.2 fun j => k j e (add_right_comm g e _ ▸ near.near_add (y.right j).2))).mono fun n x =>
      .solve (y.zero.2 n) x.1 x.2 fun j i => t j i (x.1 i).1 (x.2 j).1 (by abel)

theorem first (h : c.Holds g N N') : ∀ᶠ n in F.𝒰, (c.level n).Holds (F.deg g n) ((N n).1 _) ((N' n).1 _) := h 0 ((add_zero g).symm ▸ F.near_deg g)

theorem corner (h : c.Holds g N N') (k : c.IsCorner π) : c.Holds g N (π.push N') := fun e _ near => (h e near).mono fun n x => by
  simpa only [k.push x.1, Submodule.map_id] using! x.map ((c.level n).takes_lim x.1 x.1 .id)

end Holds

namespace Tracks

theorem of_tendsto {γ : Type*} {l : Filter γ} {N : γ → E.Sub} {N' : γ → E'.Sub} (h : Tendsto N l (large I)) (k : Tendsto N' l (large I'))
    (f : ∃ᶠ x in l, c.Holds g (N x) (N' x)) : c.Tracks g I I' := (h.prodMk k).frequently f

theorem principal (h : c.Holds g N N') : c.Tracks g (.principal N) (.principal N') := by simpa [Tracks, large_principal]

theorem add (h : c.Tracks g I I') (e) : c.Tracks (g + e) I I' := h.mono fun _ x => x.add e

theorem sup (h : c.Tracks g I I') (k : c.Tracks g J J') : c.Tracks g (I ⊔ J) (I' ⊔ J') :=
  of_tendsto (Union.tendsto_sup tendsto_fst.fst tendsto_snd.fst) (Union.tendsto_sup tendsto_fst.snd tendsto_snd.snd) ((frequently_prod_and.2 ⟨h, k⟩).mono fun _ x => x.1.sup x.2)

theorem inf (h : c.Tracks g I I') (k : c.Tracks g J J') : c.Tracks g (I ⊓ J) (I' ⊓ J') :=
  of_tendsto (Union.tendsto_inf tendsto_fst.fst tendsto_snd.fst) (Union.tendsto_inf tendsto_fst.snd tendsto_snd.snd) ((frequently_prod_and.2 ⟨h, k⟩).mono fun _ x => x.1.inf x.2)

theorem map (h : c.Tracks g I I') (t : c.Takes u u') : c.Tracks (g + e) (u.map I) (u'.map I') :=
  of_tendsto ((tendsto_image ..).comp tendsto_fst) ((tendsto_image ..).comp tendsto_snd) (h.mono fun _ x => x.push t)

theorem comap (h : c.Tracks (g + e) I I') (t : c.Takes u u') (p : g.Pos) : c.Tracks g (u.comap I) (u'.comap I') :=
  of_tendsto ((tendsto_image ..).comp tendsto_fst) ((tendsto_image ..).comp tendsto_snd) (h.mono fun _ x => x.pull t p)

theorem iff : c.Tracks g I I' ↔ ∀ A ∈ I, ∀ A' ∈ I', ∃ N ∈ I, ∃ N' ∈ I', A ≤ N ∧ A' ≤ N' ∧ c.Holds g N N' := by
  refine ⟨fun h A a A' b => ?_, fun h k => ?_⟩
  · obtain ⟨x, ⟨p, q⟩, r⟩ := ((((eventually_mem I).and (eventually_ge a)).prod_mk ((eventually_mem I').and (eventually_ge b))).and_frequently h).exists
    exact ⟨_, p.1, _, q.1, p.2, q.2, r⟩
  · obtain ⟨_, ⟨A, a, p⟩, _, ⟨A', b, q⟩, k⟩ := eventually_prod_iff.1 k
    obtain ⟨N, a, N', b, l, m, r⟩ := h A a A' b
    exact k (p N a l) (q N' b m) r

theorem iSup {κ : Type*} [Nonempty κ] {I : κ → E.Part} {I' : κ → E'.Part} (h : ∀ k, c.Tracks g (I k) (I' k)) : c.Tracks g (⨆ k, I k) (⨆ k, I' k) := by
  let p (A A') := ∃ N ∈ ⨆ k, I k, ∃ N' ∈ ⨆ k, I' k, A ≤ N ∧ A' ≤ N' ∧ c.Holds g N N'
  have sup {A A' B B'} : p A A' → p B B' → p (A ⊔ B) (A' ⊔ B') := fun ⟨_, a, _, b, l, m, h⟩ ⟨_, a', _, b', l', m', k⟩ =>
    ⟨_, Order.Ideal.sup_mem a a', _, Order.Ideal.sup_mem b b', sup_le_sup l l', sup_le_sup m m', h.sup k⟩
  have one {k A A'} (a : A ∈ I k) (b : A' ∈ I' k) : p A A' := let ⟨N, a, N', b, r⟩ := iff.1 (h k) A a A' b; ⟨N, le_iSup I k a, N', le_iSup I' k b, r⟩
  refine iff.2 fun A a A' b => ?_
  obtain ⟨B, -, l, x⟩ := Union.frequently_iff.1 (frequently_iSup (I := I) (p := (p · ⊥)) (fun a b => sup_idem (⊥ : E'.Sub) ▸ sup a b)
    fun k => (eventually_mem _).frequently.mono fun _ m => one m (I' k).bot_mem) A a
  obtain ⟨B', -, m, y⟩ := Union.frequently_iff.1 (frequently_iSup (I := I') (p := p ⊥) (fun a b => sup_idem (⊥ : E.Sub) ▸ sup a b)
    fun k => (eventually_mem _).frequently.mono fun _ => one (I k).bot_mem) A' b
  obtain ⟨N, a, N', b, u, v, r⟩ := sup x y
  exact ⟨N, a, N', b, l.trans (le_sup_left.trans u), m.trans (le_sup_right.trans v), r⟩

theorem solve {α β : Type} [Fintype α] [Fintype β] {s : ∀ n, System α β (E.M n)} {s' : ∀ n, System α β (E'.M n)} {a : α → Point} {b : β → Point} {I J I' J' i₀}
    (h : ∀ i, c.Tracks (a i) (I i) (I' i)) (k : ∀ j, c.Tracks (b j) (J j) (J' j))
    (t : ∀ {N A N' A'}, (∀ i, c.Holds (a i) (N i) (N' i)) → (∀ j, c.Holds (b j) (A j) (A' j)) → c.Holds g (Sub.solve s N A i₀) (Sub.solve s' N' A' i₀)) :
    c.Tracks g (Stage.solve s I J i₀) (Stage.solve s' I' J' i₀) := by
  simp only [Tracks, frequently_iff_neBot] at h k
  have := (pi_neBot.2 h).prod (pi_neBot.2 k)
  generalize e : (Filter.pi _ ×ˢ Filter.pi _ : Filter _) = l at this
  have p i := Filter.tendsto_inf.1 (show Tendsto (·.1 i) l (large (I i) ×ˢ large (I' i) ⊓ 𝓟 {x | c.Holds (a i) x.1 x.2}) from e ▸ (tendsto_eval_pi _ i).comp tendsto_fst)
  have q j := Filter.tendsto_inf.1 (show Tendsto (·.2 j) l (large (J j) ×ˢ large (J' j) ⊓ 𝓟 {x | c.Holds (b j) x.1 x.2}) from e ▸ (tendsto_eval_pi _ j).comp tendsto_snd)
  exact of_tendsto (tendsto_solve s (p · |>.1.fst) (q · |>.1.fst) i₀) (tendsto_solve s' (p · |>.1.snd) (q · |>.1.snd) i₀)
    (((eventually_all.2 fun i => tendsto_principal.1 (p i).2).and (eventually_all.2 fun j => tendsto_principal.1 (q j).2)).frequently.mono fun _ m => t m.1 m.2)

theorem corner (h : c.Tracks g I I') (k : c.IsCorner π) : c.Tracks g I (π.map I') :=
  of_tendsto tendsto_fst ((tendsto_image ..).comp tendsto_snd) (h.mono fun _ x => x.corner k)

theorem size (h : c.Tracks g I I') (k : c.IsCorner π) : (π.map I').size g = I.size g :=
  tendsto_nhds_unique_of_frequently_eq (large_size ((tendsto_image ..).comp tendsto_snd) g) (large_size tendsto_fst g) <| h.mono fun _ x =>
    tendsto_nhds_unique_of_eventuallyEq (Sub.tendsto_size ..) (Sub.tendsto_size ..) <| x.first.mono fun n x =>
      (congrArg (· / _) ((congrArg (xs · ⊥) (k.push x.1 _)).trans x.excess_map_lim_bot_eq_mul)).trans (by rw [div_mul_comm, mul_div_cancel_right₀ _ (E'.pos n).ne']; rfl)

theorem exc (h : c.Tracks g I I') (t : c.Tracks g J J') (k : c.IsCorner π) : Stage.exc g (π.map I') (π.map J') = Stage.exc g I J := by
  rw [Stage.exc, ← π.gc.l_sup, (h.sup t).size k, t.size k]; rfl

theorem sits (h : c.Tracks g I I') (k : c.IsCorner π) : Sits g (π.map I') I' :=
  (tendsto_nhds_unique_of_frequently_eq (tendsto_excess_large ((tendsto_image ..).comp tendsto_snd) tendsto_snd g) tendsto_const_nhds <| h.mono fun _ x =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_excess₂ ..) tendsto_const_nhds <| x.first.mono fun _ x =>
      (congrArg (· / _) (relLength_eq_zero_of_le ((k.push x.1 _).trans_le x.corner_le))).trans (zero_div _)).le

theorem excess_map_corner_eq (h : c.Tracks g I I') (t : c.Tracks g J J') (k : c.IsCorner π) : Stage.exc g (π.map I') J' = Stage.exc g I J := by
  refine le_antisymm (((Sits.of_le le_rfl).excess_le_excess₂ (t.sits k)).trans_eq (h.exc t k)) ?_
  have := Endo.endo_excess_map_eq_comap k.shift g (π.map I') (π.map J')
  rw [add_zero, (h.corner k).exc t k] at this; exact this.trans_le (excess_mono₂ le_rfl (π.gc.le_u_l J') g)

end Tracks

end Copy

end FormsAsCovers.Summit.Products.Lat
