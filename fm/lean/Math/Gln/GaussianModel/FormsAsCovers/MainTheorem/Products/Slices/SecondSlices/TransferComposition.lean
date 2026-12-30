import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightIntervals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ClosedSubspaces

namespace FormsAsCovers.Summit.Products.Lat.Second

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Stage Flight

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' E'' : Stage F} {g : Point}
  {𝒟 : Family E} {𝒟' : Family E'} {𝒟'' : Family E''} {I J : E.Part} {c : Lat.Copy E E'} {c' : Lat.Copy E' E''} {c'' : Lat.Copy E E''}

def Composes (c : Lat.Copy E E') (c' : Lat.Copy E' E'') (c'' : Lat.Copy E E'') : Prop := ∀ n a u, c''.lim n a a u = c'.lim n a a (c.lim n a a u)

theorem Composes.pow (h : Composes c c' c'') (m) : Composes (c.pow m) (c'.pow m) (c''.pow m) := fun n a U => by
  let V : (Fin (m.q n) → (E.M n).obj a) →ₗ[(E.Y n).Cᵐᵒᵖ] Fin (m.q n) → (E.M n).obj a := U
  let u (i j : Fin (m.q n)) := LinearMap.proj i ∘ₗ V ∘ₗ LinearMap.single _ (fun _ => (E.M n).obj a) j
  have k v i : V v i = ∑ j, u i j (v j) := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
    rfl
  refine LinearMap.ext fun v => funext fun i => (Rough.Copy.pow_apply (f := c''.level n) k v i).trans (.trans ?_
    (Rough.Copy.pow_apply (f := c'.level n) (Rough.Copy.pow_apply (f := c.level n) k) v i).symm)
  exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (h n a _) _

theorem sits_of_rows {N A : E.Sub} (h : ∀ᶠ n in F.𝒰, (N n).1 (F.deg g n) ≤ (A n).1 _) : Sits g (.principal N) (.principal A) :=
  le_of_tendsto (tendsto_excess₂ g N A) (h.mono fun n l => by
    rw [term_sub]
    change (Rk ((N n).1 _ ⊔ (A n).1 _) _).toReal / _ - _ ≤ _
    rw [sup_of_le_right l]; exact (sub_self _).le)

theorem Composes.sits (h : Composes c c' c'') {π I' I'' J''} (corner : c''.IsCorner π) (s : c.Tracks g I I') (t : c'.Tracks g I' I'') (r : c''.Tracks g I J'') :
    Sits g (π.map J'') I'' := by
  refine .mono ?_ (π.gc.monotone_l (show J'' ≤ ⨆ N : J'', .principal N.1 from fun N k =>
    le_iSup (fun N : J'' => Order.Ideal.principal N.1) ⟨N, k⟩ Order.Ideal.mem_principal_self)) le_rfl
  rw [π.gc.l_iSup]
  refine .iSup_le fun A => ?_
  obtain ⟨N, a, N'', -, -, l, r⟩ := Copy.Tracks.iff.1 r _ I.bot_mem _ A.2
  obtain ⟨N₁, -, N', a, l₁, -, s⟩ := Copy.Tracks.iff.1 s _ a _ I'.bot_mem
  obtain ⟨N₂, -, B, a, l₂, -, t⟩ := Copy.Tracks.iff.1 t _ a _ I''.bot_mem
  rw [π.map_principal]
  refine (sits_of_rows (N := π.push N'') (A := B) ?_).mono (Order.Ideal.principal_le_iff.2 (π.gc_push.monotone_l l)) (Order.Ideal.principal_le_iff.2 a)
  filter_upwards [r.first, s.first, t.first] with n r s t
  obtain ⟨p, x, y⟩ := r.exists_proj
  exact ((corner.push r.isConvex _).trans (y.symm.trans (congrArg LinearMap.range (h n _ p)))).trans_le
    (t.lower r.isConvex ((s.lower r.isConvex (x.trans_le (l₁ n _))).trans (l₂ n _)))

variable [NeZero d]

set_option linter.unusedSectionVars false

theorem same_map (t : Transfer 𝒟 𝒟') (a : 𝒟.Def g I) (b : 𝒟.Def g J) (s : Same g I J) : Same g (t.map g I) (t.map g J) :=
  ⟨(t.exc a b).trans_le s.le, (t.exc b a).trans_le s.ge⟩

theorem len_map (t : Transfer 𝒟 𝒟') (a : 𝒟.Def g I) : exc g (t.map g I) 𝒟'.bot = exc g I 𝒟.bot :=
  ((Same.refl _).exc (.of (t.bot a.has))).symm.trans (t.exc a (.bot a.has))

theorem same_sup (t : Transfer 𝒟 𝒟') (a : 𝒟.Def g I) (b : 𝒟.Def g J) : Same g (t.map g (I ⊔ J)) (t.map g I ⊔ t.map g J) :=
  have l := (t.mono g).le_map_sup I J
  ⟨by rw [Sits, excess_eq_sub_of_le le_sup_right l, excess_sup_self₂, t.exc (a.sup b) b, t.exc a b, excess_sup_self₂, sub_self], .of_le l⟩

theorem Composes.same (h : Composes c c' c'') {π π' π''} (m : c.Maps π 𝒟 𝒟') (m' : c'.Maps π' 𝒟' 𝒟'') (m'' : c''.Maps π'' 𝒟 𝒟'') (a : 𝒟.Def g I) :
    Same g (m''.transfer.map g I) (m'.transfer.map g (m.transfer.map g I)) := by
  obtain ⟨I', b, s, x⟩ := m.exists_inside a
  obtain ⟨I'', k, t, y⟩ := m'.exists_inside b
  obtain ⟨J'', -, r⟩ := m''.exists_tracks a
  have le : Sits g (m''.transfer.map g I) (m'.transfer.map g (m.transfer.map g I)) :=
    ((m''.sits_map r).trans ((h.sits m''.corner s t r).sup_le (.of_le (k.bot_le m'.fine')))).trans
      ((Same.of (m'.gap_inside b k t y)).le.trans (same_map m'.transfer b (m.transfer.isDef a) (.of (m.gap_inside a b s x))).le)
  have u := len_map m''.transfer a
  have v := (len_map m'.transfer (m.transfer.isDef a)).trans (len_map m.transfer a)
  rw [excess_eq_size_sub_size_of_le ((m''.transfer.isDef a).bot_le m'.fine')] at u
  rw [excess_eq_size_sub_size_of_le ((m'.transfer.isDef (m.transfer.isDef a)).bot_le m'.fine')] at v
  exact ⟨le, show exc _ _ _ ≤ 0 by linarith [le.eq, size_sub g (m''.transfer.map g I) (m'.transfer.map g (m.transfer.map g I))]⟩

theorem same_trans {K : Rounding F.first} {K' : Rounding F.second} (c : Lat.Copy E E') (c' : Lat.Copy E' E'') {I} (a : (K.both K' E).Def g I) :
    Same g (((c.trans c').both K K').map g I) ((c'.both K K').map g ((c.both K K').map g I)) :=
  ((Composes.pow (c := c) (c' := c') (c'' := c.trans c') (fun _ _ _ => rfl) _).pow _).same (c.maps_both K K') (c'.maps_both K K') ((c.trans c').maps_both K K') a

end FormsAsCovers.Summit.Products.Lat.Second
