import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.Point

namespace SteinbergRankThree.Separation.Orbit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {K L : Lin} [Tensor K] [Tensor L] {ι : Type} [Finite ι] {x : Galois.Point K L} (h : ∀ X Y : K.Sub Unit, rk (X ⊔ Y) ≤ rk (x X ⊔ x Y))
include h

theorem graphIso_value {Q I : K.Sub Unit} {R} (r : GraphIso R ⊥ (Q.pow ι) ⊥ I) (d : Q ⊓ I = ⊥) : GraphIso (x R) ⊥ (x (Q.pow ι)) ⊥ ((x R).map .snd) := by
  have := Fintype.ofFinite ι
  have inf (X Y : K.Sub Unit) : x (X ⊓ Y) = x X ⊓ x Y := x.map_inf_iff.2 (x.map_sup_of_rk (h X Y))
  let f (i : ι) : Mat (ι ⊕ Unit) Unit := .snd - .pull fun _ => .inl i
  let N i := R.map (f i)
  have src {a} (m : a ∈ R) i : (fun _ => a (.inl i)) ∈ Q := by simpa using mem_pow.1 (r.source.le (Lin.Sub.mem_map.2 ⟨a, m, rfl⟩)) i
  have tgt {a} (m : a ∈ R) : Mat.snd.app a ∈ I := r.target.le (Lin.Sub.mem_map.2 ⟨a, m, rfl⟩)
  have app {M : Lin} i (a : ι ⊕ Unit → M.M) : (f i).app a = Mat.snd.app a - fun _ => a (.inl i) := by ext; simp [f]
  have inj {a} (m : a ∈ R) (z : Mat.snd.app a = 0) i : a (.inl i) = 0 := congrFun (f := a ∘ Sum.inl) (g := 0) (Lin.Sub.mem_bot.1 (r.kernel.le
    (Lin.Sub.mem_comap.2 (by convert m; ext (i | i) <;> simp; simpa using (congrFun z i).symm)))) i
  have zero {w} (a : w ∈ Q) (b : w ∈ I) : w = 0 := Lin.Sub.mem_bot.1 (d.le ⟨a, b⟩)
  have a i : N i ⊓ Q = ⊥ := bot_unique fun w ⟨n, q⟩ => by
    obtain ⟨a, m, rfl⟩ := Lin.Sub.mem_map.1 n
    have z := zero (by simpa [app] using add_mem (show _ ∈ Q from q) (src m i)) (tgt m)
    rw [app, z, inj m z]; exact Lin.Sub.mem_bot.2 (sub_self _)
  have b : I ⊓ Finset.univ.inf N = ⊥ := bot_unique fun w ⟨t, n⟩ => by
    obtain ⟨a, m, rfl⟩ := Lin.Sub.mem_map.1 (r.target.ge t)
    have z i : a (.inl i) = 0 := by
      obtain ⟨b, k, e⟩ := Lin.Sub.mem_map.1 (Finset.inf_le (f := N) (Finset.mem_univ i) n)
      rw [app] at e
      have z := zero (src k i) (by simpa [← e] using sub_mem (tgt k) (tgt m))
      simpa [show b (.inl i) = 0 from congrFun z ()] using inj (sub_mem m k) (by rw [map_sub, ← e, z]; simp) i
    exact r.slack.le (Lin.Sub.mem_comap.2 (by convert m; ext (i | i) <;> simp [z]))
  have le i : x R ≤ (x (N i)).comap (f i) := x.le_comap (map_le_iff.1 le_rfl)
  have slack : (x R).comap .inr = ⊥ := by
    classical
    suffices ∀ s : Finset ι, (x R).comap .inr ≤ x (I ⊓ s.inf N) by simpa [b] using this .univ
    intro s
    induction s using Finset.induction with
    | empty => exact fun w m => by simpa using x.le_comap (map_le_iff.1 r.target.le) m
    | insert i s _ k => rw [Finset.inf_insert, inf_left_comm, inf]; exact le_inf (fun w m => by simpa [app, ← Pi.zero_def] using le i m) k
  refine ⟨eq_of_le_of_rk_le (r.source ▸ x.map_le _ _) ?_, bot_unique fun w m => Lin.Sub.mem_bot.2 (funext fun i => ?_), rfl, slack⟩
  · have p := PSpec.rk_comap_fst_inf R ⊤
    have q := PSpec.rk_comap_fst_inf (x R) ⊤
    simp [slack, r.slack, r.source] at p q
    simp [← q, p]
  have n : (fun _ => w i) ∈ x (N i) := by simpa [app, ← Pi.zero_def] using le i m
  have q : (fun _ => w i) ∈ x Q := by
    simpa [Function.comp_def] using x.le_comap (f := .pull fun _ => .inl i) (X := R) (Y := Q) (fun a m => by simpa [Function.comp_def] using src m i) m
  exact congrFun (Lin.Sub.mem_bot.1 ((by rw [← inf, a]; simp : x (N i) ⊓ x Q = ⊥).le ⟨n, q⟩)) ()

theorem keeps_of_unit [Complete K] [IsRich K] (X Y : K.Sub ι) : rk (X ⊔ Y) ≤ rk (x X ⊔ x Y) := by
  have k := rich_top (Ω := K)
  obtain ⟨Q, -, -, -, q⟩ := k.exists_between (N' := (⊥ : K.Sub Unit)) (N := ⊤) (t := (Nat.card ι + 1)⁻¹) trivial trivial bot_le (by simp; positivity)
    (by simp [inv_le_one_of_one_le₀])
  obtain ⟨A, c, oX, oY⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨B, b, oQ⟩ := Site.exists_large (eventually_on Q)
  obtain ⟨g, d⟩ := Site.exists_disjoint b c
  have i {Z : K.Sub ι} (o : On A Z) : Indep Z (perm g Q) := On.indep o (On.image oQ g) d
  rw [← (perm g).rk_eq] at q
  generalize perm g Q = Q at q i
  obtain ⟨I, -, c⟩ := k.exists_isCompl (X := Q) (le_baseConstantPart (k := ⊤) trivial)
  obtain ⟨R, -, r⟩ := k.exists_graphIso (E := Q.pow ι) (F := I) (E' := ⊥) (F' := ⊥) trivial trivial trivial trivial bot_le bot_le (by
    have := rk_sup_add_inf Q I
    simp [c.sup_eq_top, c.inf_eq_bot, q] at this ⊢
    field_simp at this ⊢; linarith)
  have s := graphIso_value h r c.inf_eq_bot
  have e {Z : K.Sub ι} (l : Z ≤ Q.pow ι) : x (R.relImage Z) = (x R).relImage (x Z) :=
    x.eq_of_ge (x.relImage_le (r.source ▸ l) (by simp [s.slack])) (by
      rw [r.rk_relImage, s.rk_relImage, inf_eq_left.2 l, inf_eq_left.2 (x.mono l)]; simp)
  have key {X Y : K.Sub ι} (a : X ≤ Q.pow ι) (b : Y ≤ Q.pow ι) : dist X Y ≤ dist (x X) (x Y) := by
    rw [← r.dist_relImage ⟨bot_le, a⟩ ⟨bot_le, b⟩, ← s.dist_relImage ⟨bot_le, x.mono a⟩ ⟨bot_le, x.mono b⟩, ← e a, ← e b]
    simp only [dist_eq_excess_add_excess, exc, x.rk_eq]; gcongr ?_ - _ + (?_ - _) <;> apply h
  replace key := key (inf_le_right (a := X)) (inf_le_right (a := Y))
  simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, x.rk_eq] at key
  simp only [x.map_inf_pow (i oX), x.map_inf_pow (i oY), ← inf_inf_distrib_right, inf_comm Y X, inf_comm (x Y) (x X)] at key
  rw [rk_inf_pow (i ((On A).inf oX oY)), rk_inf_pow (X := x X ⊓ x Y) (.of_apart ((Apart _).inf (x.indep (i oX)).apart (x.indep (i oY)).apart))] at key
  have : rk (x X ⊓ x Y) ≤ rk (X ⊓ Y) := le_of_mul_le_mul_right (by rw [x.rk_eq] at key; linarith) (show 0 < rk Q by rw [q]; positivity)
  linarith [rk_sup_add_inf X Y, rk_sup_add_inf (x X) (x Y), x.rk_eq X, x.rk_eq Y]

end SteinbergRankThree.Separation.Orbit
