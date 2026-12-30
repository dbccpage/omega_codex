import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.BlockMatching
import Gln.GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.Main

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter
open scoped Pointwise

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {e l b b' : ℕ} {μ δ : ℝ} {N : Set F} {x y : F}

theorem apart_move (J : GaussianFoundations.Site ↪ GaussianFoundations.Site) : x ⫫ y → move J x ⫫ move J y := fun ⟨_, a, b⟩ =>
  (lies_move J a).apart (lies_move J b) (disjoint_image_of_injective J.injective disjoint_compl_right)

def slot (l b : ℕ) (k : ℕ × ℕ) : ℕ × ℕ := (k.1 + l, k.2 * 2 ^ l + b % 2 ^ l)

theorem slot_injective : (slot l b).Injective := fun _ _ h => by simpa [slot, Prod.ext_iff] using h
theorem slot_mod (h : b < 2 ^ l) (k) : (slot l b k).2 % 2 ^ l = b := by simp [slot, Nat.mod_eq_of_lt h]

variable (r : Ray K F e μ δ)

def block (p : 0 ≤ δ) (l b : ℕ) : Ray K F e (μ / 2 ^ (e * l)) δ where
  V k := od '' r.V (slot l b k)
  one_mem _ := ⟨1, r.one_mem _, map_one _⟩
  finite _ := (r.finite _).image _
  trivial := (r.trivial.preimage (slot_injective (l := l) (b := b)).injOn).subset fun k n z => n (by simp [z, singleton_one])
  apart _ _ n := forall_mem_image.2 fun x a => forall_mem_image.2 fun y b => apart_move _ (r.apart (slot_injective.ne n) x a y b)
  rich {j k} h := by
    have := excess_image_oddEmbedding (K := K) (Λ := μ / 2 ^ (e * (j + l))) (r.finite (slot l b (j, k))) finite_empty
    rw [image_empty] at this
    rw [div_div, ← pow_add, ← mul_add, add_comm l, this]
    refine le_trans (by gcongr <;> simp) (r.rich ?_)
    have := Nat.mod_lt b (Nat.two_pow_pos l)
    rw [pow_add]; dsimp only; linarith [Nat.mul_le_mul_right (2 ^ l) (show k + 1 ≤ _ from h)]

variable (p : 0 ≤ δ)

theorem mem_block (m : x ∈ (block r p l b).prod) : ∃ L : List _, L.Nodup ∧ x ∈ od '' ((L.map (slot l b)).map r.V).prod :=
  m.imp fun L => And.imp_right fun m => by rwa [image_list_prod, List.map_map, List.map_map]

theorem sep_block (h : b < 2 ^ l) (k : b' < 2 ^ l) (n : b ≠ b') : Transport.Sep (block r p l b).prod (block r p l b').prod := fun x m y m' => by
  obtain ⟨L, -, x, m, rfl⟩ := mem_block r p m
  obtain ⟨L', -, y, m', rfl⟩ := mem_block r p m'
  refine apart_move _ (sep_prod ?_ x ‹_› y ‹_›)
  simp only [List.forall_mem_map]
  refine fun u _ => .symm (sep_prod ?_)
  simp only [List.forall_mem_map]
  exact fun v _ => r.apart fun e => n (by rw [← slot_mod h v, ← e, slot_mod k])

def site : ℕ → GaussianFoundations.Site ↪ GaussianFoundations.Site
  | 0 => GaussianFoundations.TestsBoundedBy.even
  | b + 1 => (site b).trans GaussianFoundations.TestsBoundedBy.odd

theorem move_site (b) (x : F) : move (site (b + 1)) x = od (move (site b) x) := (move_move' ..).symm

theorem apart_site : ∀ {b b'}, b < b' → move (site b) x ⫫ move (site b') y
  | 0, _ + 1, _ => move_site _ y ▸ evenEmbedding_apart_oddEmbedding ..
  | _ + 1, _ + 1, h => by rw [move_site, move_site]; exact apart_move _ (apart_site (by omega))

def power (N : Set F) (k : ℕ) : Set F := ((List.range k).map fun b => move (site b) '' N).prod

theorem power_succ (k) : power N (k + 1) = tens N (power N k) := by
  simp only [power, List.prod_range_succ', tens, image_list_prod, List.map_map, Function.comp_def, image_image, move_site]; rfl

theorem tendsto_power {E : Type} [AddCommGroup E] [Module ℚ E] {Y : Pads K E} (h : Y.Axioms) (D) (k : ℕ) :
    Tendsto (power · k) (Y.sections D) (Y.sections (k • D)) := by
  induction k with
  | zero => exact fun U m => Eventually.of_forall (f := Y.sections D) (p := fun _ => 1 ∈ U) fun _ => Y.one_mem_sections (by simpa using m)
  | succ k ih => simpa only [power_succ, succ_nsmul'] using! h.tendsto_tens.comp (tendsto_id.prodMk ih)

def factor (N : Set F) (l b : ℕ) : Set F := ev '' (move (site b) '' N) * (block r p l b).prod

theorem sep_ev (N : Set F) : Transport.Sep (ev '' N) (block r p l b).prod := forall_mem_image.2 fun _ _ _ m =>
  let ⟨_, _, _, _, e⟩ := mem_block r p m; e ▸ evenEmbedding_apart_oddEmbedding ..

theorem sep_factor (h : b' < 2 ^ l) (k : b < b') : Transport.Sep (factor r p N l b) (factor r p N l b') :=
  sep_mul (sep_mul (by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩ _ ⟨_, ⟨y, -, rfl⟩, rfl⟩; exact apart_move _ (apart_site k).symm) (sep_ev r p _)).symm
    (sep_mul (sep_ev r p _).symm (sep_block r p h (k.trans h) k.ne')).symm

theorem prod_factor : ((List.range (2 ^ l)).map (factor r p N l)).prod ⊆ tens (power N (2 ^ l)) r.prod := by
  suffices ∀ j ≤ 2 ^ l, ∀ x ∈ ((List.range j).map (factor r p N l)).prod,
      ∃ L : List (ℕ × ℕ), L.Nodup ∧ (∀ k ∈ L, k.2 % 2 ^ l < j) ∧ x ∈ tens (power N j) (L.map r.V).prod from
    fun x m => let ⟨_, n, _, m⟩ := this _ le_rfl x m; tens_mono le_rfl (r.subset_prod n) m
  intro j
  induction j with
  | zero => exact fun _ x m => ⟨[], by simpa [power, tens] using m⟩
  | succ j ih =>
    simp only [power, List.prod_range_succ]
    rintro lt _ ⟨x, a, _, ⟨_, ⟨s, b, rfl⟩, w, c, rfl⟩, rfl⟩
    obtain ⟨L, n, small, a⟩ := ih (by omega) x a
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_tens.1 a
    obtain ⟨L', n', w, hw, rfl⟩ := mem_block r p c
    have new : ∀ k ∈ L'.map (slot l j), k.2 % 2 ^ l = j := List.forall_mem_map.2 fun _ _ => slot_mod lt _
    refine ⟨L ++ L'.map (slot l j), n.append (n'.map slot_injective) fun k a b => (small k a).ne (new k b),
      List.forall_mem_append.2 ⟨fun k m => Nat.lt_succ_of_lt (small k m), fun k m => by simp [new k m]⟩,
      mem_tens.2 ⟨_, mul_mem_mul hu b, v * w, by rw [List.map_append, List.prod_append]; exact mul_mem_mul hv hw, ?_⟩⟩
    simpa using (commute_evenEmbedding_oddEmbedding s v).mul_mul_mul_comm ..

theorem exists_block (s : ℕ) {ε : ℝ} (pos : 0 < ε) (e a : ℕ) : ∃ l, ∃ C > (0 : ℝ), ∀ {K F : Type} [OpField K] [OpField F] [Consts K F] (P : Zero.Points K F)
    {μ δ : ℝ} (r : Ray K F e μ δ) (p : 0 ≤ δ) {N : Set F}, 1 ≤ μ → δ ≤ 1 / 4 → N.Finite → 1 ∈ N →
      excess K (((2 ^ l * a : ℕ) + 2) ^ e * μ) (tens (power N (2 ^ l)) r.prod) ∅ ≤ δ → ∃ b n : ℕ, μ / 2 ^ (e * l) ≤ n ∧ n ≤ C * (μ / 2 ^ (e * l)) ∧
        excess K n (block r p l b).prod ∅ ≤ 1 / 4 ∧ P.Sees (factor r p N l b) s n ε := by
  obtain ⟨c, sees⟩ := Zero.exists_sees s pos
  obtain ⟨l, big⟩ : ∃ l : ℕ, c * ((l + (a + 2)) * e + e * l + 1) ≤ 2 ^ l := by
    obtain ⟨m, h⟩ : ∃ m, c * ((a + 6) * e + 1) < m := exists_gt _
    refine ⟨m + m, le_trans (b := m * m) ?_ (pow_add 2 m m ▸ Nat.mul_self_le_mul_self Nat.lt_two_pow_self.le)⟩
    nlinarith [Nat.mul_le_mul_right m h.le, Nat.mul_le_mul_left (c * ((a + 2) * e + 1)) (show 1 ≤ m by omega)]
  generalize eL : (l + (a + 2)) * e + e * l = L at big
  refine ⟨l, ((c + 1) * 2 ^ L + 1) * (1 + 2 ^ (e * l)), by positivity, fun {K F} _ _ _ P μ δ r p N hμ hδ fin one few => ?_⟩
  have eμ : μ / 2 ^ (e * l) * 2 ^ (e * l) = μ := by field_simp
  have m0 : 0 < μ / 2 ^ (e * l) := by positivity
  have oN b : (1 : F) ∈ ev '' (move (site b) '' N) := ⟨1, ⟨1, one, map_one (moveHom _)⟩, map_one _⟩
  have sub b : (block r p l b).prod ⊆ factor r p N l b := subset_mul_right _ (oN b)
  have oF b : 1 ∈ factor r p N l b := sub b ⟨[], by simp⟩
  replace few : excess K (2 ^ L * (μ / 2 ^ (e * l))) ((List.range (2 ^ l)).map (factor r p N l)).prod ∅ ≤ 1 / 4 := by
    refine (excess_mono ?_ (prod_factor r p) le_rfl).trans (few.trans hδ)
    rw [← eL, pow_add, mul_assoc, mul_comm _ (μ / _), eμ, pow_mul, pow_add]; gcongr
    exact_mod_cast by nlinarith [Nat.one_le_two_pow (n := l), Nat.lt_two_pow_self (n := a + 2)]
  obtain ⟨b, lt, sees⟩ := sees P (factor r p N l) L _ _ m0 big (fun b _ => ⟨((fin.image _).image _).mul (finite_ray _), oF b⟩) (fun _ h _ k => sep_factor r p h k)
    (le_trans (by linarith) (((block r p l 0).rich (l := 0) (k := 0) one_pos).trans
      (excess_mono (by simp) (fun x m => sub 0 ⟨[(0, 0)], by simpa⟩) le_rfl))) few
  have l1 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ one_le_two
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, (c + 1) * 2 ^ L * (μ / 2 ^ (e * l) + 1) ≤ n ∧ n < (c + 1) * 2 ^ L * (μ / 2 ^ (e * l) + 1) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have z : 0 ≤ c * 2 ^ L * (μ / 2 ^ (e * l) + 1) := by positivity
  have l2 := le_mul_of_one_le_left m0.le l1
  refine ⟨b, n, by linarith, ?_, (excess_mono (by linarith) ((sub b).trans ((Transport.subset_list_prod
    (List.forall_mem_map.2 fun b _ => oF b)).2 _ (List.mem_map_of_mem (List.mem_range.2 lt)))) le_rfl).trans few, fun f g B a b k => sees f g B a b (by linarith)⟩
  rw [mul_assoc, one_add_mul, mul_comm _ (μ / _), eμ]
  linarith [mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ (c + 1) * 2 ^ L by positivity)]

end FormsAsCovers.Sheaf.Pigeon
