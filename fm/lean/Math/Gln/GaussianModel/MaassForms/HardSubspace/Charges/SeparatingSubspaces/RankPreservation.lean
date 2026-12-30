import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.HardSubspace.Separating

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations Lin.Map
variable {L L' : Lin} {ι κ ι' κ' α : Type} [Finite ι] [Finite κ] [Finite ι'] [Finite κ'] [Finite α]

open Classical in
def entry (f : L.Map ι κ) (k : κ) (i : ι) : L.Map Unit Unit :=
  (ofMat (.pull fun _ => k)).comp (f.comp (ofMat (.of fun x j => if j = i then x () else 0)))

theorem entry_apply [DecidableEq ι] (f : L.Map ι κ) (k i x u) : entry f k i x u = f (Pi.single i (x ())) k := by
  simp only [entry, comp_apply, ofMat_apply, Mat.of_app, Mat.pull_app]
  exact congrArg (f · k) (funext fun j => by by_cases h : j = i <;> simp [h])

theorem apply_eq_sum [Fintype ι] (f : L.Map ι κ) (x k) : f x k = ∑ i, entry f k i (fun _ => x i) () := by
  classical
  simp only [entry_apply, ← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

theorem range_right (f : L.Map ι κ) : (f.right α).range = f.range.right α := by
  rw [← image_right]; exact congrArg (f.right α).image (by ext; simp)

theorem moved_range [Ranked L] {e : L.Map ι ι} (h : e.comp e = e) (g : Mat (κ × ι) (κ × ι)) :
    moved e.range g = rk (((1 - e).right κ).comp ((ofMat g).comp (e.right κ))).range / (Nat.card κ * Nat.card ι) := by
  have k : (1 - e).ker = e.range := by
    ext x; simpa [sub_eq_zero] using ⟨fun k => ⟨x, k.symm⟩, by rintro ⟨y, rfl⟩; exact congr($h y).symm⟩
  have : ((1 - e).right κ).ker = e.range.right κ := by rw [← k, ← preimage_right]; exact congrArg ((1 - e).right κ).preimage (by ext; simp [funext_iff])
  rw [moved, Lin.Map.range.eq_1 (comp ..), image_comp, rk_image, this, image_comp, image_ofMat, ← range_right]

variable [World L] [World L']

abbrev Consts (L : Lin) [World L] : Type := (Neutral : Class L).subring Unit

structure Takes (φ : Consts L →+* Consts L') (f : L.Map ι κ) (f' : L'.Map ι κ) : Prop where
  neutral : Neutral.HasMap f
  mem (k i) : (entry f k i, entry f' k i) ∈ ((Subring.subtype _).prod ((Subring.subtype _).comp φ)).range

theorem exists_takes (φ : Consts L →+* Consts L') {f : L.Map ι κ} (h : Neutral.HasMap f) : ∃ f', Neutral.HasMap f' ∧ Takes φ f f' := by
  classical
  have := Fintype.ofFinite ι
  let a k i : Consts L := ⟨entry f k i, (Class.HasMap.ofMat _).comp (h.comp (.ofMat _))⟩
  refine ⟨(ofMat (.pull (·, ()))).comp ((matrix fun k i => (φ (a k i)).1).comp (ofMat (.pull Prod.fst))),
    (Class.HasMap.ofMat _).comp ((Class.HasMap.matrix (P := Neutral) fun k i => (φ (a k i)).2).comp (.ofMat _)), h, fun k i => ⟨a k i, Prod.ext rfl ?_⟩⟩
  ext x u
  simp only [entry_apply, comp_apply, ofMat_apply, Mat.pull_app, matrix_apply]
  rw [Fintype.sum_eq_single i (by simp +contextual), Pi.single_eq_same]; rfl

namespace Takes
variable {φ : Consts L →+* Consts L'} {f g : L.Map ι κ} {f' g' : L'.Map ι κ}

theorem unique (h : Takes φ f f') (h' : Takes φ f g') : f' = g' := by
  have := Fintype.ofFinite ι
  have e k i : entry f' k i = entry g' k i := by
    obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (h.mem k i) (h'.mem k i)
    obtain rfl : a = b := Subtype.ext (congr($x.1).trans congr($y.1).symm)
    exact congr($(x.symm.trans y).2)
  ext x k; rw [apply_eq_sum, apply_eq_sum g']; simp only [e]

theorem comp {g : L.Map κ α} {g'} (h : Takes φ g g') (h' : Takes φ f f') : Takes φ (g.comp f) (g'.comp f') := by
  classical
  have := Fintype.ofFinite κ
  have e {L : Lin} (g : L.Map κ α) (f : L.Map ι κ) a i : entry (g.comp f) a i = ∑ k, entry g a k * entry f k i := by
    ext x u; rw [entry_apply, comp_apply, apply_eq_sum g]; simp [entry_apply]
  refine ⟨h.1.comp h'.1, fun a i => ?_⟩
  rw [e, e, prod_mk_sum]; refine Subring.sum_mem _ fun k _ => ?_
  rw [← Prod.mk_mul_mk]; exact Subring.mul_mem _ (h.mem a k) (h'.mem k i)

theorem sub (h : Takes φ f f') (h' : Takes φ g g') : Takes φ (f - g) (f' - g') :=
  ⟨h.1.sub h'.1, fun k i => by simpa only [entry, sub_comp, comp_sub, Prod.mk_sub_mk] using sub_mem (h.mem k i) (h'.mem k i)⟩

theorem ofMat (m : Mat ι κ) : Takes φ (ofMat m) (ofMat m) := by
  classical
  have e {L : Lin} k i : entry (.ofMat m : L.Map ι κ) k i = m.row k i • 1 := by
    ext x u
    simp only [entry_apply, ofMat_apply, Mat.app, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.linearCombination_apply, zsmul_apply]
    rw [Finsupp.sum_eq_single i (by simp +contextual) (by simp), Pi.single_eq_same]; rfl
  exact ⟨.ofMat m, fun k i => by rw [e, e]; exact zsmul_mem (Subring.one_mem _) (m.row k i)⟩

theorem one : Takes φ (1 : L.Map ι ι) 1 := by simpa using ofMat (φ := φ) (1 : Mat ι ι)

theorem right (α : Type) [Finite α] (h : Takes φ f f') : Takes φ (f.right α) (f'.right α) := by
  classical
  have e {L : Lin} (f : L.Map ι κ) a b k i : entry (f.right α) (a, k) (b, i) = if a = b then entry f k i else 0 := by
    ext x u; split_ifs with h <;> simp [entry_apply, h]
    exact congrArg (f · k) (by ext; simp [Pi.single_apply])
  exact ⟨h.1.right, fun (a, k) (b, i) => by rw [e, e]; split_ifs; exacts [h.mem k i, zero_mem _]⟩

variable (rich : (Integers.constants L).Rich)
include rich

theorem rk_le {g : L.Map ι' κ'} {g'} (h : Takes φ f f') (h' : Takes φ g g') (l : rk f.range ≤ rk g.range) : rk f'.range ≤ rk g'.range := by
  obtain ⟨D, d, i⟩ := rich.exists_isCompl (X := g.ker) (le_baseConstantPart (h'.1.preimage Neutral.bot))
  obtain ⟨F, n, -, le, r⟩ := rich.exists_between (Integers.constants L).bot d bot_le (t := rk f.range) (by simp)
    (by linarith [rk_add_of_isCompl i, g.rk_ker_add_range])
  obtain ⟨v, nv, ker, rfl⟩ := rich.exists_map (h.1.preimage Neutral.bot) n (r ▸ f.rk_ker_add_range)
  obtain ⟨u, nu, sub, -⟩ := rich.exists_extension (((h'.1.comp nv).pair h.1).image Neutral.top) <| bot_unique fun y m => by
    obtain ⟨x, -, e⟩ := mem_image.1 (mem_comap_inr.1 m)
    obtain ⟨a, rfl⟩ := Sum.elim_eq_iff.1 ((pair_apply ..).symm.trans e)
    exact mem_preimage.1 (ker.le (mem_preimage.2 (i.inf_eq_bot.le ⟨mem_preimage.2 a, le (mem_image.2 ⟨x, trivial, rfl⟩)⟩)))
  have e : u.comp (g.comp v) = f := ext fun x => by simpa using mem_graph.1 (sub (mem_image.2 ⟨x, trivial, rfl⟩))
  obtain ⟨⟨u', -, a⟩, v', -, b⟩ := And.intro (exists_takes φ nu) (exists_takes φ nv)
  rw [h.unique (e ▸ a.comp (h'.comp b)), Lin.Map.range, image_comp, image_comp]
  exact (rk_image_le ..).trans (rk_mono (image_mono _ le_top))

theorem rk_eq (h : Takes φ f f') : rk f'.range = rk f.range := by
  have le (p q : ℕ) := (h.right (Fin q)).rk_le rich (one (ι := Fin p))
  have ge (p q : ℕ) := (one (ι := Fin p)).rk_le rich (h.right (Fin q))
  simp only [range_right, rk_right, image_one, rk_top, Nat.card_eq_fintype_card, Fintype.card_fin] at le ge
  by_contra ne
  obtain ⟨q, lt⟩ := exists_lt_nsmul (abs_sub_pos.2 ne) 1
  have p : 0 ≤ q * rk f.range := mul_nonneg q.cast_nonneg (rk_nonneg _)
  have a := (le _ q (Nat.le_ceil _)).trans_lt (Nat.ceil_lt_add_one p)
  have b := (Nat.sub_one_lt_floor _).trans_le (ge _ q (Nat.floor_le p))
  rw [nsmul_eq_mul] at lt; obtain e | e := abs_choice (rk f'.range - rk f.range) <;> rw [e] at lt <;> linarith

end Takes

theorem exists_moved_eq (swaps : (Neutral : Class L).HasSwaps) (φ : Consts L →+* Consts L') {X : L.Sub ι} (n : Neutral X) :
    ∃ X' : L'.Sub ι, Neutral X' ∧ ∀ {κ : Type} [Finite κ] (g : Mat (κ × ι) (κ × ι)), moved X' g = moved X g := by
  have rich : (Integers.constants L).Rich := .of_hasSwaps (Integers.hasPackings le_rfl) swaps le_rfl
  obtain ⟨C, c, i⟩ := rich.exists_isCompl (X := X) (le_baseConstantPart n)
  obtain ⟨e, n, t⟩ := exists_takes φ (hasMap_projAlong i n c)
  have sq : (projAlong i).comp (projAlong i) = projAlong i := ext (by simp)
  have r : (projAlong i).range = X := by simp [image_projAlong]
  refine ⟨e.range, n.image Neutral.top, fun g => .trans ?_ congr(moved $r g)⟩
  rw [moved_range sq, moved_range ((t.comp t).unique (sq.symm ▸ t)), (((Takes.one.sub t).right _).comp ((Takes.ofMat g).comp (t.right _))).rk_eq rich]

end Maass.HardSubspace₂.Charges
