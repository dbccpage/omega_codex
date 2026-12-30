import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SubspaceTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.ApproximateComplements

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point} {E E' : Stage F}
  {I J : E.Part} {I' J' : E'.Part} {𝒟 : Family E} {𝒟' : Family E'} {π : E'.Endo 0} {η : ℝ} {c : Copy E E'}

open Stage

local notation "𝐞" => Dir.by Dir.one 1

variable (F) in
abbrev Frame.Polys (e : Point) (n : ι) := FreeAbelianGroup {φ : X.E F.n₀ // ∀ p, X.val _ p φ ≤ (F.deg e n).1 p}

def Stage.polyHom (E : Stage F) (n) : F.Polys e n →+ E.scalars e n := FreeAbelianGroup.lift fun φ => ⟨_, (Lat.unit _ φ.1).2, unit_mem _ φ.2⟩

abbrev Stage.ofPoly (E : Stage F) (f : ∀ n, F.Polys e n) : E.Scalar e := .of fun n => E.polyHom n (f n)

theorem Copy.takes_poly (c : Copy E E') (f : ∀ n, F.Polys e n) : c.Takes (E.ofPoly f).endo (E'.ofPoly f).endo := ⟨rfl, fun {n a b} p q h => by
  have k : b - a = F.deg e n := sub_eq_of_eq_add' h.symm
  change (c.level n).Takes a b (E.scalarAct e n a b (E.polyHom n (f n))) (E'.scalarAct e n a b (E'.polyHom n (f n)))
  induction f n using FreeAbelianGroup.induction_on with
  | zero => simpa only [map_zero] using c.takes_zero p q
  | of φ => simpa only [Model.Over.mul, k, polyHom, FreeAbelianGroup.lift_apply_of] using! c.takes_unit (n := n) p q (by rw [k]; exact φ.2)
  | neg _ t => simpa only [map_neg, zero_sub] using (c.takes_zero p q).sub t
  | add _ _ s t => simpa only [map_add, zero_sub, sub_neg_eq_add] using s.sub ((c.takes_zero p q).sub t)⟩

theorem Family.Def.exists_polys (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (p : 0 < η) :
    ∃ s : Finset (∀ n, F.Polys 𝐞 n), exc g (s.inf fun f => (E.ofPoly f).endo.comap (𝒟.span 𝐞 I)) I ≤ 𝒟.lack g I + 2 * η := by
  classical
  let K (s : Finset (∀ n, F.Polys 𝐞 n)) := s.inf fun f => (E.ofPoly f).endo.comap (𝒟.span 𝐞 I)
  obtain ⟨k, le⟩ := 𝒟.exists_le_kernel g 𝐞 I ⊤ p
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (k : ℝ)
  obtain ⟨s, near⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ s, Part.size (K s) g) q)
  obtain ⟨f, gen⟩ := exists_general_of (E.polyHom (e := 𝐞)) (fun _ : Unit => g) (fun _ => K s) fun _ => 𝒟.span 𝐞 I
  have ins : K (insert f s) = K s ⊓ _ := Finset.inf_insert.trans (inf_comm ..)
  have isDef : 𝒟.Def g (K (insert f s)) := Finset.inf_induction (.top h.has) (fun _ a _ => a.inf) fun _ _ => .comap (by simp) (fine.scalar _) h.has (h.span fine (by simp))
  have a : Sits (g + 𝐞) (𝒟.span 𝐞 (K (insert f s))) ((E.ofPoly f).endo.map (K s) ⊔ 𝒟.span 𝐞 I) := by
    refine .sup_le ((fine.plain isDef).sits_span fun _ p => ?_) (.of_le (le_sup_of_le_right le_sup_right))
    obtain ⟨κ, _, φ, l, dv⟩ := F.mem_kept (e := 𝐞) p (by simp) (by simp)
    exact ⟨κ, _, fun j => E.ofPoly fun n => .of ⟨φ n j, l n j⟩, fun n => by simpa only [ofPoly, polyHom, FreeAbelianGroup.lift_apply_of] using! dv n _, fun j => ins ▸ gen _ ()⟩
  have b := a.excess_le_excess₂ (.of_le (le_refl (𝒟.span 𝐞 I)))
  rw [excess_sup_self₂, Scalar.scalar_excess_map_eq_comap, excess_eq_size_sub_size_inf g, ← ins] at b
  have := ciInf_le (f := fun s => Part.size (K s) g) ⟨_, Set.forall_mem_range.2 fun _ => size_mono g _root_.bot_le⟩ (insert f s)
  exact ⟨insert f s, (le le_top).trans (by nlinarith [k.cast_nonneg (α := ℝ)])⟩

theorem Stage.Endo.excess_eq_map_sup_add_inf_comap (sharp : π.shift = F.deg 0) (g) (B : E'.Part) (l : I' ≤ J') :
    exc g J' I' = exc g (π.map J' ⊔ B) (π.map I' ⊔ B) + exc g (J' ⊓ π.comap B) (I' ⊓ π.comap B) := by
  have k I := (Endo.endo_excess_map_eq_comap sharp g I B).trans (excess_eq_size_sub_size_inf ..)
  simp only [add_zero, exc] at k
  rw [excess_eq_size_sub_size_of_le l, excess_eq_size_sub_size_of_le (inf_le_inf_right _ l), excess_eq_size_sub_size_of_le (sup_le_sup_right (π.gc.monotone_l l) B)]; linarith [k I', k J']

namespace Copy.Maps

variable (m : c.Maps π 𝒟 𝒟')
include m

theorem exists_inside (h : 𝒟.Def g I) : ∃ I', 𝒟'.Def g I' ∧ c.Tracks g I I' ∧ Sits g I' (π.map I' ⊔ 𝒟'.bot) := by
  obtain ⟨J, a, t⟩ := m.exists_tracks h
  have s := sup_of_le_left (h.bot_le m.fine) ▸ (t.corner m.corner).sup (.principal (m.base h.has))
  exact ⟨_, by simpa only [add_zero] using! a.map rfl m.op_corner, s, (t.sits_of s m.corner (.of_le le_rfl)).sup (.of_le le_rfl)⟩

theorem lack_le (slopes : 𝒟'.Slopes F.first) (h : 𝒟.Def g I) (k : 𝒟'.Def g I') (t : c.Tracks g I I') (inside : Sits g I' (π.map I' ⊔ 𝒟'.bot)) :
    𝒟'.lack g I' ≤ 𝒟.lack g I := Family.le_of_forall_mul 2 fun η p => by
  obtain ⟨s, small⟩ := h.exists_polys m.fine p
  have r {g} {I : E'.Part} : Sits g I I := .of_le le_rfl
  have base {g} (p : 𝒟.Has g) : c.Tracks g 𝒟.bot 𝒟'.bot := .principal (m.base p)
  have a := gap_eq_zero.1 ((m.fine.plain h).gap_monomial (e := 𝐞) (by simp) (by simp))
  have b := gap_eq_zero.1 ((m.fine'.plain k).gap_monomial (e := 𝐞) (by simp) (by simp))
  obtain ⟨S, S', u, a, b⟩ : ∃ S S', c.Tracks (g + 𝐞) S S' ∧ Sits (g + 𝐞) S (𝒟.span 𝐞 I) ∧ Sits (g + 𝐞) (𝒟'.span 𝐞 I') S' :=
    ⟨_, _, (t.span 𝐞).sup (base (h.has.add _)), a.2.sup (.of_le le_rfl), b.1.sup r⟩
  have key (s : Finset (∀ n, F.Polys 𝐞 n)) : ∃ K, c.Tracks g K (s.inf fun f => (E'.ofPoly f).endo.comap S') ∧ Sits g K (s.inf fun f => (E.ofPoly f).endo.comap (𝒟.span 𝐞 I)) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⊤, by simpa using Tracks.principal (.top (c := c) h.has.pos), .of_le le_top⟩
    | cons f _ _ ih => simp only [Finset.inf_cons]; exact let ⟨_, v, w⟩ := ih; ⟨_, (u.comap (c.takes_poly f) h.has.pos).inf v, (a.comap _).inf w⟩
  obtain ⟨K, v, w⟩ := key s
  refine k.lack_le m.fine' (C := s.card + (d + 1)) (by positivity) fun J j l => ?_
  have far := (excess_finsetInf_le_sum₂ s g J fun f => (E'.ofPoly f).endo.comap S').trans (s.sum_le_card_nsmul _ _ fun f _ =>
    (Scalar.scalar_excess_map_eq_comap ..).ge.trans ((Sits.of_le (J := 𝒟'.span 𝐞 J) ((map_le_span _ J).trans le_sup_left)).excess_le_excess₂ b))
  generalize (s.inf fun f => (E'.ofPoly f).endo.comap S') = K' at v far
  have first : exc g (π.map J ⊔ 𝒟'.bot) (π.map I' ⊔ 𝒟'.bot) ≤ exc g J K' + exc g K I := by
    have := (Endo.endo_excess_map_eq_comap m.corner.shift g J (π.map K')).trans_le (excess_mono₂ le_rfl (π.gc.le_u_l K') g)
    rw [add_zero] at this
    linarith [excess_sup_sup_le₂ g (π.map J) 𝒟'.bot (π.map I') 𝒟'.bot, excess_self₂ g 𝒟'.bot, excess_triangle₃ g (π.map J) (π.map K') (π.map I'), v.exc t m.corner]
  have up := π.gc.le_u (m.fine'.map_bot m.op_corner)
  have none : Sits (g + 𝐞) (𝒟'.span 𝐞 I' ⊓ π.comap 𝒟'.bot) 𝒟'.bot := by
    have e := Endo.excess_eq_map_sup_add_inf_comap m.corner.shift (g + 𝐞) 𝒟'.bot (J' := 𝒟'.span 𝐞 I') le_sup_right
    have : Sits _ (𝒟'.span 𝐞 I') (𝒟'.span 𝐞 _) := (inside.span 𝐞).sup r
    rw [m.fine'.span_map_sup m.op_corner, Family.span_bot] at this
    rw [inf_of_le_left up, sup_of_le_right (m.fine'.map_bot m.op_corner)] at e
    exact show _ ≤ _ by linarith [this.excess_le_excess₂ (r (I := 𝒟'.bot))]
  have second := (slopes (j.inf (.comap (e := 0) rfl m.op_corner k.has (.bot (k.has.add 0))))).1.trans (mul_le_mul_of_nonneg_left (c := exc (g + 𝐞) (𝒟'.span 𝐞 J) (𝒟'.span 𝐞 I'))
    (((Sits.of_le (le_inf (𝒟'.span_mono 𝐞 inf_le_left) (π.gc.le_u ((m.fine'.map_span_le m.op_corner (π.gc.l_le inf_le_right) 𝐞).trans (𝒟'.span_bot 𝐞).le)))).excess_le_excess₂ none).trans
      ((le_add_of_nonneg_left (excess_nonneg₃ ..)).trans (Endo.excess_eq_map_sup_add_inf_comap m.corner.shift _ _ (𝒟'.span_mono 𝐞 l)).ge)) (by positivity))
  rw [nsmul_eq_mul] at far
  linarith [Endo.excess_eq_map_sup_add_inf_comap m.corner.shift g 𝒟'.bot l, w.excess_le_excess₂ (.of_le (le_refl I)), excess_mono₂ (le_refl (J ⊓ π.comap 𝒟'.bot)) (le_inf (k.bot_le m.fine') up) g]

end Copy.Maps

end FormsAsCovers.Summit.Products.Lat
